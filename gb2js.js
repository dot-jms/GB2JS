#!/usr/bin/env node
/**
 * gb2js.js - Game Boy (Sharp LR35902) ROM -> JavaScript static recompiler
 *
 *   node gb2js.js game.gb [-o game.js] [--entry [bank:]addr]... [--info]
 *
 * 1. Parses the cartridge header (0x0100-0x014F) and detects the MBC type.
 * 2. Recursive-descent discovery of basic blocks from the entry point, the RST
 *    vectors and the interrupt vectors. Every basic block becomes one JS function
 *    `function (r, m) { ...; return nextPC; }` where `r` is the register object
 *    and `m` is the 64KB Uint8Array memory bus.
 * 3. Emits a self-contained JS file: ROM (base64), flag/ALU helpers, MBC emulation,
 *    timer/LCD-line counters, interrupt dispatch, the compiled blocks, a JIT for
 *    ROM code static analysis missed (JP HL targets, unresolved banks), and a small
 *    interpreter used for RAM/HRAM code (self-modifying code) and whenever the JIT
 *    is unavailable (rt.useJit = false, or eval blocked by a CSP).
 *
 * Banked blocks are keyed by (bank, address). The bank is inferred by spotting
 * `LD A,imm ; LD (0x2000-0x3FFF),A` before a jump/call; anything else is JIT'd.
 */
'use strict';
const isNode = typeof process !== 'undefined' && !!(process.versions && process.versions.node) && typeof require === 'function';
const fs = isNode ? require('fs') : null;
const path = isNode ? require('path') : null;

/* ============================ 1. Cartridge header ============================ */

const LOGO = Array.from(
  'CEED6666CC0D000B03730083000C000D' +
  '0008111F8889000EDCCC6EE6DDDDD999' +
  'BBBB67636E0EECCCDDDC999FBBB9333E'.match(/../g), h => parseInt(h, 16));

// code -> [name, mapper family implemented by the emitted runtime (null = unsupported)]
const CART_TYPES = {
  0x00: ['ROM ONLY', 'none'], 0x01: ['MBC1', 'mbc1'], 0x02: ['MBC1+RAM', 'mbc1'],
  0x03: ['MBC1+RAM+BATTERY', 'mbc1'], 0x05: ['MBC2', 'mbc2'], 0x06: ['MBC2+BATTERY', 'mbc2'],
  0x08: ['ROM+RAM', 'none'], 0x09: ['ROM+RAM+BATTERY', 'none'],
  0x0B: ['MMM01', null], 0x0C: ['MMM01+RAM', null], 0x0D: ['MMM01+RAM+BATTERY', null],
  0x0F: ['MBC3+TIMER+BATTERY', 'mbc3'], 0x10: ['MBC3+TIMER+RAM+BATTERY', 'mbc3'],
  0x11: ['MBC3', 'mbc3'], 0x12: ['MBC3+RAM', 'mbc3'], 0x13: ['MBC3+RAM+BATTERY', 'mbc3'],
  0x19: ['MBC5', 'mbc5'], 0x1A: ['MBC5+RAM', 'mbc5'], 0x1B: ['MBC5+RAM+BATTERY', 'mbc5'],
  0x1C: ['MBC5+RUMBLE', 'mbc5'], 0x1D: ['MBC5+RUMBLE+RAM', 'mbc5'],
  0x1E: ['MBC5+RUMBLE+RAM+BATTERY', 'mbc5'],
  0x20: ['MBC6', null], 0x22: ['MBC7+SENSOR+RUMBLE+RAM+BATTERY', null],
  0xFC: ['POCKET CAMERA', null], 0xFD: ['BANDAI TAMA5', null],
  0xFE: ['HuC3', null], 0xFF: ['HuC1+RAM+BATTERY', null],
};

function parseHeader(rom) {
  if (rom.length < 0x150) throw new Error('File is too small to contain a Game Boy header');
  const cgbFlag = rom[0x143];
  const titleEnd = (cgbFlag === 0x80 || cgbFlag === 0xC0) ? 0x13F : 0x144;
  let title = '';
  for (let i = 0x134; i < titleEnd && rom[i] >= 0x20 && rom[i] < 0x7F; i++) title += String.fromCharCode(rom[i]);

  const cartCode = rom[0x147];
  const known = CART_TYPES[cartCode];
  const romCode = rom[0x148], ramCode = rom[0x149];
  const romBanks = romCode <= 8 ? 2 << romCode : ({ 0x52: 72, 0x53: 80, 0x54: 96 })[romCode] || 0;
  let ramBanks = ({ 0: 0, 1: 1, 2: 1, 3: 4, 4: 16, 5: 8 })[ramCode] || 0;
  const mapper = known ? known[1] : null;
  if (mapper === 'mbc2') ramBanks = 1; // built-in 512x4-bit RAM

  let hc = 0;
  for (let i = 0x134; i <= 0x14C; i++) hc = (hc - rom[i] - 1) & 0xFF;
  let gc = 0;
  for (let i = 0; i < rom.length; i++) if (i !== 0x14E && i !== 0x14F) gc = (gc + rom[i]) & 0xFFFF;
  const storedGc = (rom[0x14E] << 8) | rom[0x14F];

  return {
    title,
    cgbFlag, sgb: rom[0x146] === 0x03,
    cartTypeCode: cartCode,
    cartTypeName: known ? known[0] : 'UNKNOWN (0x' + cartCode.toString(16) + ')',
    mapper,                       // null => unsupported/unknown
    hasBattery: /BATTERY/.test(known ? known[0] : ''),
    hasTimer: /TIMER/.test(known ? known[0] : ''),
    romSizeCode: romCode, romBanks, romSizeKB: romBanks * 16,
    ramSizeCode: ramCode, ramBanks, ramSizeKB: ramBanks * 8,
    destination: rom[0x14A] === 0 ? 'Japan' : 'Overseas',
    oldLicensee: rom[0x14B], version: rom[0x14C],
    logoOk: LOGO.every((b, i) => rom[0x104 + i] === b),
    headerChecksumOk: hc === rom[0x14D],
    globalChecksumOk: gc === storedGc,
  };
}

/* ========================= 2. Runtime helpers (embedded) ========================= */
// These are emitted verbatim into the output via Function#toString().
// Flags: Z=0x80 N=0x40 H=0x20 C=0x10 (kept in r.F).

function addc(r, b, c) {
  const a = r.A, res = a + b + c;
  r.F = ((res & 0xFF) ? 0 : 0x80) | ((((a & 15) + (b & 15) + c) > 15) ? 0x20 : 0) | (res > 0xFF ? 0x10 : 0);
  r.A = res & 0xFF;
}
function subc(r, b, c, store) {
  const a = r.A, res = a - b - c;
  r.F = ((res & 0xFF) ? 0 : 0x80) | 0x40 | ((((a & 15) - (b & 15) - c) < 0) ? 0x20 : 0) | (res < 0 ? 0x10 : 0);
  if (store) r.A = res & 0xFF;
}
function add8(r, b) { addc(r, b, 0); }
function adc8(r, b) { addc(r, b, (r.F >> 4) & 1); }
function sub8(r, b) { subc(r, b, 0, true); }
function sbc8(r, b) { subc(r, b, (r.F >> 4) & 1, true); }
function cp8(r, b) { subc(r, b, 0, false); }
function and8(r, b) { r.A &= b; r.F = (r.A ? 0 : 0x80) | 0x20; }
function or8(r, b) { r.A |= b; r.F = r.A ? 0 : 0x80; }
function xor8(r, b) { r.A ^= b; r.F = r.A ? 0 : 0x80; }
function inc8(r, v) {
  const res = (v + 1) & 0xFF;
  r.F = (r.F & 0x10) | (res ? 0 : 0x80) | (((v & 15) === 15) ? 0x20 : 0);
  return res;
}
function dec8(r, v) {
  const res = (v - 1) & 0xFF;
  r.F = (r.F & 0x10) | (res ? 0 : 0x80) | 0x40 | (((v & 15) === 0) ? 0x20 : 0);
  return res;
}
function add16hl(r, v) {
  const hl = (r.H << 8) | r.L, res = hl + v;
  r.F = (r.F & 0x80) | ((((hl & 0xFFF) + (v & 0xFFF)) > 0xFFF) ? 0x20 : 0) | (res > 0xFFFF ? 0x10 : 0);
  r.H = (res >> 8) & 0xFF; r.L = res & 0xFF;
}
function addsp(r, sp, e) { // e = unsigned immediate byte; used by ADD SP,e8 and LD HL,SP+e8
  const s = (e << 24) >> 24;
  r.F = ((((sp & 15) + (e & 15)) > 15) ? 0x20 : 0) | ((((sp & 0xFF) + e) > 0xFF) ? 0x10 : 0);
  return (sp + s) & 0xFFFF;
}
function cbop(r, k, v) { // 0 RLC 1 RRC 2 RL 3 RR 4 SLA 5 SRA 6 SWAP 7 SRL
  let res, c;
  switch (k) {
    case 0: c = v >> 7; res = ((v << 1) | c) & 0xFF; break;
    case 1: c = v & 1; res = (v >> 1) | (c << 7); break;
    case 2: c = v >> 7; res = ((v << 1) | ((r.F >> 4) & 1)) & 0xFF; break;
    case 3: c = v & 1; res = (v >> 1) | (((r.F >> 4) & 1) << 7); break;
    case 4: c = v >> 7; res = (v << 1) & 0xFF; break;
    case 5: c = v & 1; res = (v >> 1) | (v & 0x80); break;
    case 6: c = 0; res = ((v << 4) | (v >> 4)) & 0xFF; break;
    default: c = v & 1; res = v >> 1; break;
  }
  r.F = (res ? 0 : 0x80) | (c ? 0x10 : 0);
  return res;
}
function bit(r, n, v) { r.F = (r.F & 0x10) | 0x20 | (((v >> n) & 1) ? 0 : 0x80); }
function daa(r) {
  let a = r.A, c = r.F & 0x10;
  if (!(r.F & 0x40)) {
    if (c || a > 0x99) { a += 0x60; c = 0x10; }
    if ((r.F & 0x20) || (a & 15) > 9) a += 6;
  } else {
    if (c) a -= 0x60;
    if (r.F & 0x20) a -= 6;
  }
  a &= 0xFF;
  r.F = (a ? 0 : 0x80) | (r.F & 0x40) | c;
  r.A = a;
}
function push(r, m, v) { r.SP = (r.SP - 2) & 0xFFFF; w(r.SP, v & 0xFF); w((r.SP + 1) & 0xFFFF, (v >> 8) & 0xFF); }
function pop(r, m) {
  const lo = m[r.SP]; r.SP = (r.SP + 1) & 0xFFFF;
  const hi = m[r.SP]; r.SP = (r.SP + 1) & 0xFFFF;
  return lo | (hi << 8);
}
const HELPER_FNS = [addc, subc, add8, adc8, sub8, sbc8, cp8, and8, or8, xor8, inc8, dec8,
  add16hl, addsp, cbop, bit, daa, push, pop];

/* ===================== 3. LR35902 -> JS code generator ===================== */
// Self-contained on purpose: it is embedded in the output file for the JIT fallback.

function createCodegen() {
  const R8 = ['B', 'C', 'D', 'E', 'H', 'L', null, 'A'];
  const RP = ['BC', 'DE', 'HL', 'SP'];
  const RP2 = ['BC', 'DE', 'HL', 'AF'];
  const ALU = ['add8', 'adc8', 'sub8', 'sbc8', 'and8', 'xor8', 'or8', 'cp8'];
  const CC = ['!(r.F & 0x80)', '(r.F & 0x80)', '!(r.F & 0x10)', '(r.F & 0x10)']; // NZ Z NC C
  const INVALID = new Set([0xD3, 0xDB, 0xDD, 0xE3, 0xE4, 0xEB, 0xEC, 0xED, 0xF4, 0xFC, 0xFD]);
  const HLX = '((r.H << 8) | r.L)';
  const hex = (n, d) => '0x' + n.toString(16).toUpperCase().padStart(d || 4, '0');
  const g8 = i => (i === 6 ? 'm[' + HLX + ']' : 'r.' + R8[i]);
  const s8 = (i, e) => (i === 6 ? 'w(' + HLX + ', ' + e + ');' : 'r.' + R8[i] + ' = ' + e + ';');
  const g16 = n => (n === 'SP' ? 'r.SP' : n === 'AF' ? '((r.A << 8) | r.F)' : '((r.' + n[0] + ' << 8) | r.' + n[1] + ')');
  const s16 = (n, e) => (n === 'SP' ? 'r.SP = (' + e + ') & 0xFFFF;'
    : n === 'AF' ? '{ const t = ' + e + '; r.A = (t >> 8) & 255; r.F = t & 0xF0; }'
      : '{ const t = ' + e + '; r.' + n[0] + ' = (t >> 8) & 255; r.' + n[1] + ' = t & 255; }');

  /**
   * Translate one basic block starting at `start`.
   * read(addr) -> byte.  opts: { max, isLeader(addr) }
   * Returns { src, succ[], end, bankWrite }.  `src` is the body of function (r, m).
   */
  function genBlock(read, start, opts) {
    opts = opts || {};
    const max = opts.max || Infinity;
    const isLeader = opts.isLeader || null;
    const out = [], succ = [];
    let pc = start, cyc = 0, count = 0, lastLdA = null, bankWrite = null, ended = false;
    const sgn = v => (v << 24) >> 24;
    const done = (c, expr) => 'rt.tick(' + (cyc + c) + '); return ' + expr + ';';
    const cond = (cc, taken, notTaken) => 'if (' + CC[cc] + ') { ' + taken + ' } ' + notTaken;

    while (!ended) {
      const crossed = (start < 0x4000 && pc >= 0x4000) || (start < 0x8000 && pc >= 0x8000) || pc > 0xFFFF;
      if (pc !== start && (crossed || count >= max || (isLeader && isLeader(pc)))) {
        const tgt = pc & 0xFFFF;
        out.push(done(0, hex(tgt))); succ.push(tgt);
        break;
      }
      const op = read(pc), b1 = read((pc + 1) & 0xFFFF), b2 = read((pc + 2) & 0xFFFF);
      const n16 = b1 | (b2 << 8);
      let s = '', len = 1, c = 4, t = '';
      const at = '/* ' + hex(pc) + ' */ ';
      // IO access: tick the cycles accrued so far (through the access cycle) so LY/DIV/TIMA read/write exactly
      const io = () => { s = 'rt.tick(' + (cyc + c - 4) + '); ' + s; cyc = 0; c = 4; };

      if (INVALID.has(op)) {
        t = "throw new Error('Invalid opcode " + hex(op, 2) + " at " + hex(pc) + "');";
      } else if (op === 0x00) {
        // NOP
      } else if ((op & 0xCF) === 0x01) {                               // LD rr,d16
        const n = RP[op >> 4]; s = s16(n, hex(n16)); len = 3; c = 12;
      } else if ((op & 0xCF) === 0x02) {                               // LD (BC/DE/HL+/HL-),A
        const k = op >> 4;
        s = k < 2 ? 'w(' + g16(RP[k]) + ', r.A);'
          : '{ const a = ' + HLX + '; w(a, r.A); ' + s16('HL', 'a ' + (k === 2 ? '+' : '-') + ' 1') + ' }';
        c = 8;
      } else if ((op & 0xCF) === 0x0A) {                               // LD A,(BC/DE/HL+/HL-)
        const k = op >> 4;
        s = k < 2 ? 'r.A = m[' + g16(RP[k]) + '];'
          : '{ const a = ' + HLX + '; r.A = m[a]; ' + s16('HL', 'a ' + (k === 2 ? '+' : '-') + ' 1') + ' }';
        c = 8;
      } else if ((op & 0xCF) === 0x03) {                               // INC rr
        const n = RP[op >> 4]; s = s16(n, g16(n) + ' + 1'); c = 8;
      } else if ((op & 0xCF) === 0x0B) {                               // DEC rr
        const n = RP[op >> 4]; s = s16(n, g16(n) + ' - 1'); c = 8;
      } else if ((op & 0xC7) === 0x04) {                               // INC r
        const i = (op >> 3) & 7; s = s8(i, 'inc8(r, ' + g8(i) + ')'); c = i === 6 ? 12 : 4;
      } else if ((op & 0xC7) === 0x05) {                               // DEC r
        const i = (op >> 3) & 7; s = s8(i, 'dec8(r, ' + g8(i) + ')'); c = i === 6 ? 12 : 4;
      } else if ((op & 0xC7) === 0x06) {                               // LD r,d8
        const i = (op >> 3) & 7; s = s8(i, hex(b1, 2)); len = 2; c = i === 6 ? 12 : 8;
      } else if (op === 0x07 || op === 0x0F || op === 0x17 || op === 0x1F) { // RLCA RRCA RLA RRA
        const k = { 0x07: 0, 0x0F: 1, 0x17: 2, 0x1F: 3 }[op];
        s = 'r.A = cbop(r, ' + k + ', r.A); r.F &= 0x10;';
      } else if (op === 0x08) {                                        // LD (a16),SP
        s = '{ const a = ' + hex(n16) + '; w(a, r.SP & 255); w(a + 1, r.SP >> 8); }'; len = 3; c = 20;
      } else if ((op & 0xCF) === 0x09) {                               // ADD HL,rr
        s = 'add16hl(r, ' + g16(RP[op >> 4]) + ');'; c = 8;
      } else if (op === 0x10) {                                        // STOP (treated as 2-byte NOP)
        len = 2;
      } else if (op === 0x18) {                                        // JR e8
        len = 2; const tgt = (pc + 2 + sgn(b1)) & 0xFFFF;
        t = done(12, hex(tgt)); succ.push(tgt);
      } else if ((op & 0xE7) === 0x20) {                               // JR cc,e8
        len = 2; const tgt = (pc + 2 + sgn(b1)) & 0xFFFF, nx = (pc + 2) & 0xFFFF;
        t = cond((op >> 3) & 3, done(12, hex(tgt)), done(8, hex(nx))); succ.push(tgt, nx);
      } else if (op === 0x27) { s = 'daa(r);';
      } else if (op === 0x2F) { s = 'r.A ^= 0xFF; r.F |= 0x60;';
      } else if (op === 0x37) { s = 'r.F = (r.F & 0x80) | 0x10;';
      } else if (op === 0x3F) { s = 'r.F = (r.F & 0x80) | ((r.F & 0x10) ? 0 : 0x10);';
      } else if (op === 0x76) {                                        // HALT
        const nx = (pc + 1) & 0xFFFF; t = 'r.halted = true; ' + done(4, hex(nx)); succ.push(nx);
      } else if ((op & 0xC0) === 0x40) {                               // LD r,r
        const d = (op >> 3) & 7, sr = op & 7; s = s8(d, g8(sr)); c = (d === 6 || sr === 6) ? 8 : 4;
      } else if ((op & 0xC0) === 0x80) {                               // ALU A,r
        s = ALU[(op >> 3) & 7] + '(r, ' + g8(op & 7) + ');'; c = (op & 7) === 6 ? 8 : 4;
      } else if ((op & 0xE7) === 0xC0) {                               // RET cc
        const nx = (pc + 1) & 0xFFFF;
        t = cond((op >> 3) & 3, done(20, 'pop(r, m)'), done(8, hex(nx))); succ.push(nx);
      } else if (op === 0xC9) { t = done(16, 'pop(r, m)');             // RET
      } else if (op === 0xD9) { t = 'r.IME = true; ' + done(16, 'pop(r, m)'); // RETI
      } else if ((op & 0xCF) === 0xC1) {                               // POP
        const n = RP2[(op >> 4) & 3]; s = s16(n, 'pop(r, m)'); c = 12;
      } else if ((op & 0xCF) === 0xC5) {                               // PUSH
        const n = RP2[(op >> 4) & 3]; s = 'push(r, m, ' + g16(n) + ');'; c = 16;
      } else if (op === 0xC3) {                                        // JP a16
        len = 3; t = done(16, hex(n16)); succ.push(n16);
      } else if ((op & 0xE7) === 0xC2) {                               // JP cc,a16
        len = 3; const nx = (pc + 3) & 0xFFFF;
        t = cond((op >> 3) & 3, done(16, hex(n16)), done(12, hex(nx))); succ.push(n16, nx);
      } else if (op === 0xE9) { t = done(4, HLX);                      // JP HL
      } else if (op === 0xCD) {                                        // CALL a16
        len = 3; const nx = (pc + 3) & 0xFFFF;
        t = 'push(r, m, ' + hex(nx) + '); ' + done(24, hex(n16)); succ.push(n16, nx);
      } else if ((op & 0xE7) === 0xC4) {                               // CALL cc,a16
        len = 3; const nx = (pc + 3) & 0xFFFF;
        t = cond((op >> 3) & 3, 'push(r, m, ' + hex(nx) + '); ' + done(24, hex(n16)), done(12, hex(nx)));
        succ.push(n16, nx);
      } else if ((op & 0xC7) === 0xC6) {                               // ALU A,d8
        s = ALU[(op >> 3) & 7] + '(r, ' + hex(b1, 2) + ');'; len = 2; c = 8;
      } else if ((op & 0xC7) === 0xC7) {                               // RST
        const nx = (pc + 1) & 0xFFFF, v = op & 0x38;
        t = 'push(r, m, ' + hex(nx) + '); ' + done(16, hex(v)); succ.push(v, nx);
      } else if (op === 0xCB) {                                        // CB prefix
        len = 2;
        const x = b1 >> 6, y = (b1 >> 3) & 7, z = b1 & 7, hl = z === 6;
        if (x === 0) { s = s8(z, 'cbop(r, ' + y + ', ' + g8(z) + ')'); c = hl ? 16 : 8; }
        else if (x === 1) { s = 'bit(r, ' + y + ', ' + g8(z) + ');'; c = hl ? 12 : 8; }
        else if (x === 2) { s = s8(z, g8(z) + ' & ' + hex(~(1 << y) & 0xFF, 2)); c = hl ? 16 : 8; }
        else { s = s8(z, g8(z) + ' | ' + hex(1 << y, 2)); c = hl ? 16 : 8; }
      } else if (op === 0xE0) { s = 'w(' + hex(0xFF00 + b1) + ', r.A);'; len = 2; c = 12; if (b1 < 0x80) io();
      } else if (op === 0xF0) { s = 'r.A = m[' + hex(0xFF00 + b1) + '];'; len = 2; c = 12; if (b1 < 0x80) io();
      } else if (op === 0xE2) { s = 'w(0xFF00 | r.C, r.A);'; c = 8; io();
      } else if (op === 0xF2) { s = 'r.A = m[0xFF00 | r.C];'; c = 8; io();
      } else if (op === 0xE8) { s = 'r.SP = addsp(r, r.SP, ' + b1 + ');'; len = 2; c = 16;
      } else if (op === 0xF8) { s = s16('HL', 'addsp(r, r.SP, ' + b1 + ')'); len = 2; c = 12;
      } else if (op === 0xF9) { s = s16('SP', HLX); c = 8;
      } else if (op === 0xEA) {                                        // LD (a16),A
        s = 'w(' + hex(n16) + ', r.A);'; len = 3; c = 16; if (n16 >= 0xFF00 && n16 < 0xFF80) io();
        if (lastLdA !== null && n16 >= 0x2000 && n16 < 0x4000) bankWrite = lastLdA;
      } else if (op === 0xFA) { s = 'r.A = m[' + hex(n16) + '];'; len = 3; c = 16; if (n16 >= 0xFF00 && n16 < 0xFF80) io();
      } else if (op === 0xF3) { s = 'r.IME = false;';
      } else if (op === 0xFB) { s = 'r.IME = true;';
      } else {
        t = "throw new Error('Unhandled opcode " + hex(op, 2) + " at " + hex(pc) + "');";
      }

      if (t) { out.push(at + t); ended = true; pc += len; }
      else { if (s) out.push(at + s); cyc += c; pc += len; count++; }
      lastLdA = (op === 0x3E) ? b1 : null;
    }
    return { src: out.join('\n'), succ, end: pc, bankWrite };
  }

  return { genBlock };
}

/* =================== 4. Emitted runtime (bus, MBC, timing, JIT) =================== */
// Placed inside String.raw: it must not contain backticks or dollar-brace sequences.

const RUNTIME = String.raw`
// ===================================================================
// Runtime: memory bus, MBC, timer/LCD counters, dispatcher, JIT fallback
// ===================================================================
function decodeRom(b64) {
  if (typeof Buffer !== 'undefined') return new Uint8Array(Buffer.from(b64, 'base64'));
  const s = atob(b64), u = new Uint8Array(s.length);
  for (let i = 0; i < s.length; i++) u[i] = s.charCodeAt(i);
  return u;
}
const rom = decodeRom(ROM_B64);
const m = new Uint8Array(0x10000);                       // the 64KB memory bus
const r = { A: 0, F: 0, B: 0, C: 0, D: 0, E: 0, H: 0, L: 0, SP: 0xFFFE, PC: 0x0100, IME: false, halted: false };
const rt = { cycles: 0, frames: 0, romBank: 1, ramBank: 0, ramOn: false, rtcSel: false,
  bank1: 1, bank2: 0, mode: 0, lowBank: 0, romLo: 1, romHi: 0, keys: 0, useJit: true,
  stats: { jit: 0, interp: 0 }, tick: tick };
const hooks = { onVBlank: function () {}, onSerial: function (b) {}, onScanline: function (y) {},
  onApuPre: function () {}, onApu: function (a, v) {}, onReset: function () {} };
const ramBanks = [];
for (let i = 0; i < RAM_BANKS; i++) ramBanks.push(new Uint8Array(0x2000));
let div = 0, timaCyc = 0, lcdCyc = 0, ly = 0, statLine = false;
const TIMA_PERIOD = [1024, 16, 64, 256];
const B0 = Object.create(null), BK = [];                 // compiled blocks: fixed region / per-bank
const bk = n => BK[n] || (BK[n] = Object.create(null));

function reset() {
  m.fill(0);
  m.set(rom.subarray(0, 0x8000));                        // banks 0 and 1
  Object.assign(r, { A: 0x01, F: 0xB0, B: 0x00, C: 0x13, D: 0x00, E: 0xD8, H: 0x01, L: 0x4D,
    SP: 0xFFFE, PC: 0x0100, IME: false, halted: false });
  Object.assign(rt, { cycles: 0, frames: 0, romBank: 1, ramBank: 0, ramOn: false, rtcSel: false,
    bank1: 1, bank2: 0, mode: 0, lowBank: 0, romLo: 1, romHi: 0 });
  if (ramBanks.length) m.set(ramBanks[0], 0xA000);
  div = timaCyc = lcdCyc = ly = 0; statLine = false;
  m[0xFF00] = 0xCF; m[0xFF0F] = 0xE1; m[0xFF40] = 0x91; m[0xFF41] = 0x85;
  m[0xFF47] = 0xFC; m[0xFF48] = 0xFF; m[0xFF49] = 0xFF;
  hooks.onReset();
}

// ---- cartridge mapper ----
function setRomBank(n) {
  n %= ROM_BANKS;
  if (n === rt.romBank) return;
  rt.romBank = n;
  m.set(rom.subarray(n * 0x4000, n * 0x4000 + 0x4000), 0x4000);
}
function setRamBank(n) {
  if (!ramBanks.length) return;
  n %= ramBanks.length;
  if (n === rt.ramBank) return;
  ramBanks[rt.ramBank].set(m.subarray(0xA000, 0xC000));
  rt.ramBank = n;
  m.set(ramBanks[n], 0xA000);
}
// MBC1: 0x2000-0x3FFF = low 5 bits of the ROM bank (0 -> 1), 0x4000-0x5FFF = upper 2 bits, 0x6000-0x7FFF = mode.
// Mode 1 on carts > 512KB also remaps 0x0000-0x3FFF to bank (bank2 << 5); that region is then interpreted.
function mbc1Sync() {
  setRomBank((rt.bank2 << 5) | rt.bank1);
  setRamBank(rt.mode ? rt.bank2 : 0);
  const low = (rt.mode && ROM_BANKS > 32) ? ((rt.bank2 << 5) % ROM_BANKS) : 0;
  if (low !== rt.lowBank) { rt.lowBank = low; m.set(rom.subarray(low * 0x4000, low * 0x4000 + 0x4000), 0); }
}
function mbcWrite(a, v) {
  switch (MAPPER) {
    case 'mbc1':
      if (a < 0x2000) rt.ramOn = (v & 0x0F) === 0x0A;
      else if (a < 0x4000) { rt.bank1 = (v & 0x1F) || 1; mbc1Sync(); }
      else if (a < 0x6000) { rt.bank2 = v & 3; mbc1Sync(); }
      else { rt.mode = v & 1; mbc1Sync(); }
      break;
    case 'mbc2':
      if (a < 0x4000) { if (a & 0x100) setRomBank((v & 0x0F) || 1); else rt.ramOn = (v & 0x0F) === 0x0A; }
      break;
    case 'mbc3':
      if (a < 0x2000) rt.ramOn = (v & 0x0F) === 0x0A;
      else if (a < 0x4000) setRomBank((v & 0x7F) || 1);
      else if (a < 0x6000) { if (v <= 3) { rt.rtcSel = false; setRamBank(v); } else rt.rtcSel = (v >= 8 && v <= 0x0C); }
      break;                                              // RTC registers are stubbed
    case 'mbc5':
      if (a < 0x2000) rt.ramOn = (v & 0x0F) === 0x0A;
      else if (a < 0x3000) { rt.romLo = v; setRomBank(rt.romLo | (rt.romHi << 8)); }
      else if (a < 0x4000) { rt.romHi = v & 1; setRomBank(rt.romLo | (rt.romHi << 8)); }
      else if (a < 0x6000) setRamBank(v & 0x0F);
      break;
    default: break;                                       // no mapper: ROM writes ignored
  }
}

// ---- joypad: keys bitmask = Right Left Up Down (bits 0-3), A B Select Start (bits 4-7) ----
function joyp(sel) {
  sel &= 0x30;
  let n = 0x0F;
  if (!(sel & 0x10)) n &= ~(rt.keys & 0x0F);
  if (!(sel & 0x20)) n &= ~((rt.keys >> 4) & 0x0F);
  return 0xC0 | sel | (n & 0x0F);
}

// ---- bus writes (every store emitted by the transpiler goes through here) ----
function ioWrite(a, v) {
  if (a >= 0xFF10 && a <= 0xFF3F) { hooks.onApuPre(); m[a] = v; hooks.onApu(a, v); return; }   // sound regs + wave RAM
  switch (a) {
    case 0xFF00: m[a] = joyp(v); return;
    case 0xFF02:
      m[a] = v;
      if (v === 0x81) { hooks.onSerial(m[0xFF01]); m[a] = v & 0x7F; m[0xFF0F] |= 0x08; }
      return;
    case 0xFF04: div = 0; m[a] = 0; return;
    case 0xFF0F: m[a] = v | 0xE0; return;
    case 0xFF41: m[a] = (v & 0x78) | (m[a] & 0x07) | 0x80; return;
    case 0xFF44: m[a] = 0; ly = 0; lcdCyc = 0; return;
    case 0xFF46: {
      const s = v << 8;
      for (let i = 0; i < 160; i++) m[0xFE00 + i] = m[(s + i) & 0xFFFF];
      m[a] = v; return;
    }
    default: m[a] = v;
  }
}
function w(a, v) {
  a &= 0xFFFF; v &= 0xFF;
  if (a < 0x8000) { mbcWrite(a, v); return; }
  if (a < 0xA000) { m[a] = v; return; }
  if (a < 0xC000) { if (rt.ramOn && ramBanks.length && !rt.rtcSel) m[a] = MAPPER === 'mbc2' ? (v | 0xF0) : v; return; }
  if (a < 0xE000) { m[a] = v; if (a < 0xDE00) m[a + 0x2000] = v; return; }
  if (a < 0xFE00) { m[a] = v; m[a - 0x2000] = v; return; }
  if (a >= 0xFF00 && a < 0xFF80) { ioWrite(a, v); return; }
  m[a] = v;
}

// ---- timing: DIV/TIMA, LY/STAT mode, VBlank + timer interrupt flags ----
function tick(c) {
  rt.cycles += c;
  div = (div + c) & 0xFFFF;
  m[0xFF04] = div >> 8;
  const tac = m[0xFF07];
  if (tac & 4) {
    timaCyc += c;
    const p = TIMA_PERIOD[tac & 3];
    while (timaCyc >= p) {
      timaCyc -= p;
      if (m[0xFF05] === 0xFF) { m[0xFF05] = m[0xFF06]; m[0xFF0F] |= 0x04; } else m[0xFF05]++;
    }
  }
  if (m[0xFF40] & 0x80) {
    lcdCyc += c;
    while (lcdCyc >= 456) {
      lcdCyc -= 456;
      if (ly < 144) hooks.onScanline(ly);                 // line 'ly' just finished (PPU hook)
      ly = (ly + 1) % 154;
      if (ly === 144) { m[0xFF0F] |= 0x01; rt.frames++; hooks.onVBlank(); }
    }
    const mode = ly >= 144 ? 1 : lcdCyc < 80 ? 2 : lcdCyc < 252 ? 3 : 0;
    const lyc = ly === m[0xFF45], st = m[0xFF41];
    m[0xFF44] = ly;
    m[0xFF41] = (st & 0xF8) | (lyc ? 4 : 0) | mode;
    // STAT interrupt (IF bit 1): rising edge of the OR of the enabled sources (LYC, HBlank, VBlank, OAM)
    const line = (lyc && (st & 0x40)) || (mode === 0 && (st & 0x08)) || (mode === 1 && (st & 0x10)) || (mode === 2 && (st & 0x20));
    if (line && !statLine) m[0xFF0F] |= 0x02;
    statLine = !!line;
  } else { lcdCyc = 0; ly = 0; m[0xFF44] = 0; m[0xFF41] &= 0xF8; statLine = false; }
}

// ---- JIT for ROM code the static pass could not see (JP HL targets, unresolved banks) ----
const HNAMES = Object.keys(HELPERS);
function build(src) {
  return new Function(...HNAMES, 'w', 'rt', 'return function (r, m) {' + src + '\n}')(...HNAMES.map(k => HELPERS[k]), w, rt);
}
function jit(pc) {
  if (!rt.useJit) return null;                            // null => caller interprets instead
  try {
    const g = CG.genBlock(a => m[a & 0xFFFF], pc, { max: 256 });
    const fn = build(g.src);
    rt.stats.jit++;
    if (pc < 0x4000) B0[pc] = fn; else bk(rt.romBank)[pc] = fn;
    return fn;
  } catch (e) { rt.useJit = false; return null; }         // e.g. eval blocked by a CSP
}

// ---- fallback interpreter: one instruction per call, same semantics and cycle counts as the blocks ----
const IR8 = ['B', 'C', 'D', 'E', 'H', 'L', null, 'A'];
const ALUF = [add8, adc8, sub8, sbc8, and8, xor8, or8, cp8];
function rd8(i) { return i === 6 ? m[(r.H << 8) | r.L] : r[IR8[i]]; }
function wr8(i, v) { if (i === 6) w((r.H << 8) | r.L, v); else r[IR8[i]] = v; }
function rp(n) { return n === 0 ? (r.B << 8) | r.C : n === 1 ? (r.D << 8) | r.E : n === 2 ? (r.H << 8) | r.L : r.SP; }
function setRp(n, v) {
  v &= 0xFFFF;
  if (n === 0) { r.B = v >> 8; r.C = v & 255; } else if (n === 1) { r.D = v >> 8; r.E = v & 255; }
  else if (n === 2) { r.H = v >> 8; r.L = v & 255; } else r.SP = v;
}
function cond(k) { return k === 0 ? !(r.F & 0x80) : k === 1 ? !!(r.F & 0x80) : k === 2 ? !(r.F & 0x10) : !!(r.F & 0x10); }
function interpOne() {
  const pc = r.PC, op = m[pc], b1 = m[(pc + 1) & 0xFFFF];
  const n16 = b1 | (m[(pc + 2) & 0xFFFF] << 8);
  let len = 1, c = 4, jp = -1;
  rt.stats.interp++;
  if (op === 0x00) {
  } else if (op === 0xD3 || op === 0xDB || op === 0xDD || op === 0xE3 || op === 0xE4 || op === 0xEB ||
    op === 0xEC || op === 0xED || op === 0xF4 || op === 0xFC || op === 0xFD) {
    throw new Error('Invalid opcode 0x' + op.toString(16) + ' at 0x' + pc.toString(16));
  } else if ((op & 0xCF) === 0x01) { setRp(op >> 4, n16); len = 3; c = 12;
  } else if ((op & 0xCF) === 0x02) {
    const k = op >> 4; c = 8;
    if (k < 2) w(rp(k), r.A); else { const a = rp(2); w(a, r.A); setRp(2, k === 2 ? a + 1 : a - 1); }
  } else if ((op & 0xCF) === 0x0A) {
    const k = op >> 4; c = 8;
    if (k < 2) r.A = m[rp(k)]; else { const a = rp(2); r.A = m[a]; setRp(2, k === 2 ? a + 1 : a - 1); }
  } else if ((op & 0xCF) === 0x03) { setRp(op >> 4, rp(op >> 4) + 1); c = 8;
  } else if ((op & 0xCF) === 0x0B) { setRp(op >> 4, rp(op >> 4) - 1); c = 8;
  } else if ((op & 0xC7) === 0x04) { const i = (op >> 3) & 7; wr8(i, inc8(r, rd8(i))); c = i === 6 ? 12 : 4;
  } else if ((op & 0xC7) === 0x05) { const i = (op >> 3) & 7; wr8(i, dec8(r, rd8(i))); c = i === 6 ? 12 : 4;
  } else if ((op & 0xC7) === 0x06) { const i = (op >> 3) & 7; wr8(i, b1); len = 2; c = i === 6 ? 12 : 8;
  } else if (op === 0x07 || op === 0x0F || op === 0x17 || op === 0x1F) { r.A = cbop(r, (op >> 3) & 3, r.A); r.F &= 0x10;
  } else if (op === 0x08) { w(n16, r.SP & 255); w(n16 + 1, r.SP >> 8); len = 3; c = 20;
  } else if ((op & 0xCF) === 0x09) { add16hl(r, rp(op >> 4)); c = 8;
  } else if (op === 0x10) { len = 2;
  } else if (op === 0x18) { len = 2; c = 12; jp = (pc + 2 + ((b1 << 24) >> 24)) & 0xFFFF;
  } else if ((op & 0xE7) === 0x20) {
    len = 2;
    if (cond((op >> 3) & 3)) { jp = (pc + 2 + ((b1 << 24) >> 24)) & 0xFFFF; c = 12; } else c = 8;
  } else if (op === 0x27) { daa(r);
  } else if (op === 0x2F) { r.A ^= 0xFF; r.F |= 0x60;
  } else if (op === 0x37) { r.F = (r.F & 0x80) | 0x10;
  } else if (op === 0x3F) { r.F = (r.F & 0x80) | ((r.F & 0x10) ? 0 : 0x10);
  } else if (op === 0x76) { r.halted = true;
  } else if ((op & 0xC0) === 0x40) { const d = (op >> 3) & 7, s = op & 7; wr8(d, rd8(s)); c = (d === 6 || s === 6) ? 8 : 4;
  } else if ((op & 0xC0) === 0x80) { ALUF[(op >> 3) & 7](r, rd8(op & 7)); c = (op & 7) === 6 ? 8 : 4;
  } else if ((op & 0xE7) === 0xC0) {
    if (cond((op >> 3) & 3)) { jp = pop(r, m); c = 20; } else c = 8;
  } else if (op === 0xC9) { jp = pop(r, m); c = 16;
  } else if (op === 0xD9) { r.IME = true; jp = pop(r, m); c = 16;
  } else if ((op & 0xCF) === 0xC1) {
    const n = (op >> 4) & 3, v = pop(r, m);
    if (n === 3) { r.A = v >> 8; r.F = v & 0xF0; } else setRp(n, v);
    c = 12;
  } else if ((op & 0xCF) === 0xC5) {
    const n = (op >> 4) & 3;
    push(r, m, n === 3 ? (r.A << 8) | r.F : rp(n)); c = 16;
  } else if (op === 0xC3) { len = 3; jp = n16; c = 16;
  } else if ((op & 0xE7) === 0xC2) {
    len = 3;
    if (cond((op >> 3) & 3)) { jp = n16; c = 16; } else c = 12;
  } else if (op === 0xE9) { jp = rp(2); c = 4;                                  // JP (HL)
  } else if (op === 0xCD) { len = 3; push(r, m, (pc + 3) & 0xFFFF); jp = n16; c = 24;
  } else if ((op & 0xE7) === 0xC4) {
    len = 3;
    if (cond((op >> 3) & 3)) { push(r, m, (pc + 3) & 0xFFFF); jp = n16; c = 24; } else c = 12;
  } else if ((op & 0xC7) === 0xC6) { ALUF[(op >> 3) & 7](r, b1); len = 2; c = 8;
  } else if ((op & 0xC7) === 0xC7) { push(r, m, (pc + 1) & 0xFFFF); jp = op & 0x38; c = 16;
  } else if (op === 0xCB) {
    len = 2;
    const x = b1 >> 6, y = (b1 >> 3) & 7, z = b1 & 7, hl = z === 6;
    if (x === 0) { wr8(z, cbop(r, y, rd8(z))); c = hl ? 16 : 8; }
    else if (x === 1) { bit(r, y, rd8(z)); c = hl ? 12 : 8; }
    else if (x === 2) { wr8(z, rd8(z) & ~(1 << y) & 0xFF); c = hl ? 16 : 8; }
    else { wr8(z, rd8(z) | (1 << y)); c = hl ? 16 : 8; }
  } else if (op === 0xE0) { len = 2; c = 12; if (b1 < 0x80) { tick(8); c = 4; } w(0xFF00 + b1, r.A);
  } else if (op === 0xF0) { len = 2; c = 12; if (b1 < 0x80) { tick(8); c = 4; } r.A = m[0xFF00 + b1];
  } else if (op === 0xE2) { tick(4); c = 4; w(0xFF00 | r.C, r.A);
  } else if (op === 0xF2) { tick(4); c = 4; r.A = m[0xFF00 | r.C];
  } else if (op === 0xE8) { r.SP = addsp(r, r.SP, b1); len = 2; c = 16;
  } else if (op === 0xF8) { setRp(2, addsp(r, r.SP, b1)); len = 2; c = 12;
  } else if (op === 0xF9) { r.SP = rp(2); c = 8;
  } else if (op === 0xEA) { len = 3; c = 16; if (n16 >= 0xFF00 && n16 < 0xFF80) { tick(12); c = 4; } w(n16, r.A);
  } else if (op === 0xFA) { len = 3; c = 16; if (n16 >= 0xFF00 && n16 < 0xFF80) { tick(12); c = 4; } r.A = m[n16];
  } else if (op === 0xF3) { r.IME = false;
  } else if (op === 0xFB) { r.IME = true;
  }
  r.PC = jp >= 0 ? jp : (pc + len) & 0xFFFF;
  tick(c);
}

// null => no compiled block: caller falls back to the interpreter
function lookup(pc) {
  if (pc >= 0x8000) return null;                          // RAM/HRAM code (self-modifying safe): always interpreted
  if (pc < 0x4000) return rt.lowBank ? null : (B0[pc] || jit(pc));
  const t = BK[rt.romBank];
  return (t && t[pc]) || jit(pc);
}

// ---- dispatcher ----
function step() {
  const pend = m[0xFFFF] & m[0xFF0F] & 0x1F;
  if (r.halted) { if (pend) r.halted = false; else { tick(4); return; } }
  if (r.IME && pend) {
    const b = pend & -pend;
    m[0xFF0F] &= ~b; r.IME = false;
    push(r, m, r.PC);
    r.PC = 0x40 + 8 * (31 - Math.clz32(b));
    tick(20);
  }
  const blk = lookup(r.PC);
  if (blk) r.PC = blk(r, m); else interpOne();
}
function runCycles(n) { const end = rt.cycles + n; while (rt.cycles < end) step(); }
function runFrames(n) { runCycles(n * 70224); }
function setKeys(mask) { rt.keys = mask & 0xFF; m[0xFF00] = joyp(m[0xFF00]); }
function flushRam() { if (ramBanks.length) ramBanks[rt.ramBank].set(m.subarray(0xA000, 0xC000)); return ramBanks; }
`;

const RUNTIME_TAIL = String.raw`
// ---------------------------------------------------------------------
reset();
const api = { header: HEADER, regs: r, mem: m, rom, hooks, rt, ramBanks, reset, step, runCycles,
  runFrames, setKeys, flushRam, lookup, interpOne, cg: CG, build, blocks: { fixed: B0, banked: BK } };
if (typeof module !== 'undefined' && module.exports) module.exports = api;
else if (typeof globalThis !== 'undefined') globalThis.GBRecomp = api;

// "node thisfile.js [frames]": run headless; serial port output (e.g. test ROMs) goes to stdout
if (typeof require !== 'undefined' && typeof module !== 'undefined' && require.main === module) {
  hooks.onSerial = function (b) { process.stdout.write(String.fromCharCode(b)); };
  const n = parseInt(process.argv[2], 10) || 300;
  api.runFrames(n);
  process.stderr.write('\n[gb] ' + n + ' frames, ' + rt.cycles + ' cycles, ' + rt.stats.jit + ' JIT blocks, ' + rt.stats.interp + ' interpreted instructions\n');
}
`;

/* =============================== 5. Transpiler driver =============================== */

const hex = (n, d) => '0x' + n.toString(16).toUpperCase().padStart(d || 4, '0');
const indent = s => s.split('\n').map(l => '  ' + l).join('\n');

function normalizeBank(mapper, v, romBanks) {
  let b = null;
  if (mapper === 'mbc1') b = (v & 0x1F) || 1;
  else if (mapper === 'mbc3') b = (v & 0x7F) || 1;
  else if (mapper === 'mbc5') b = v;
  return b == null ? null : b % romBanks;
}

function transpile(rom, header, mapper, romBanks, extraEntries) {
  const cg = createCodegen();
  const key = (a, bank) => (a < 0x4000 ? a : bank * 0x10000 + a);
  const readAt = bank => a => (a < 0x4000 ? rom[a] : rom[bank * 0x4000 + (a - 0x4000)]);
  const seen = new Map();   // key -> { addr, bank }
  const work = [];          // { addr, state }  (state = bank believed mapped at 0x4000)

  const enqueue = (addr, state) => {
    addr &= 0xFFFF;
    if (addr >= 0x8000) return;                                   // RAM/IO: left to the JIT
    if (addr >= 0x4000 && (state == null || state >= romBanks)) return;
    const k = key(addr, state);
    if (seen.has(k)) return;
    seen.set(k, { addr, bank: addr < 0x4000 ? 0 : state });
    work.push({ addr, state });
  };

  // Entry point, RST vectors, interrupt vectors, user-supplied entries
  enqueue(0x0100, 1);
  for (let v = 0x00; v <= 0x38; v += 8) enqueue(v, 1);
  for (let v = 0x40; v <= 0x60; v += 8) enqueue(v, 1);
  for (const e of extraEntries) enqueue(e.addr, e.bank);

  // Pass 1: discovery (blocks may overlap here; we only collect leaders)
  while (work.length) {
    const { addr, state } = work.pop();
    const bank = addr < 0x4000 ? 0 : state;
    const g = cg.genBlock(readAt(bank == null ? 1 : bank), addr, {});
    let next = state;
    if (g.bankWrite != null) {
      const nb = normalizeBank(mapper, g.bankWrite, romBanks);
      if (nb != null) next = nb;
    }
    for (const s of g.succ) enqueue(s, next);
  }

  // Pass 2: emit, splitting every block at the next leader so none overlap
  const leaders = new Set(seen.keys());
  const entries = [...seen.values()].sort((a, b) => key(a.addr, a.bank) - key(b.addr, b.bank));
  const lines = [];
  let fixed = 0, banked = 0;
  for (const e of entries) {
    const g = cg.genBlock(readAt(e.bank), e.addr, { isLeader: a => leaders.has(key(a, e.bank)) });
    let target;
    if (e.addr < 0x4000) { target = 'B0[' + hex(e.addr) + ']'; fixed++; }
    else { target = 'bk(' + e.bank + ')[' + hex(e.addr) + ']'; banked++; }
    lines.push(target + ' = function (r, m) {\n' + indent(g.src) + '\n};');
  }
  return { code: lines.join('\n'), fixed, banked };
}

function usage() {
  console.log('Usage: node gb2js.js <rom.gb> [-o out.js] [--entry [bank:]addr]... [--info]\n' +
    '  -o, --out    output file (default: <rom>.js)\n' +
    '  --entry      extra code entry point, e.g. 0x1234 or 3:0x4567 (repeatable)\n' +
    '  --info       print the cartridge header and exit');
}

function toBase64(u8) {
  if (typeof Buffer !== 'undefined') return Buffer.from(u8).toString('base64');
  let s = '';
  for (let i = 0; i < u8.length; i += 0x8000) s += String.fromCharCode.apply(null, u8.subarray(i, i + 0x8000));
  return btoa(s);
}

// Works in Node and in the browser: raw ROM bytes in, generated JS source out.
function generate(rawIn, name, extra) {
  const raw = rawIn instanceof Uint8Array ? rawIn : new Uint8Array(rawIn);
  const h = parseHeader(raw);

  // Normalise ROM size: trust the larger of header and file, pad with 0xFF
  const romBanks = Math.max(h.romBanks, Math.ceil(raw.length / 0x4000), 2);
  const rom = new Uint8Array(romBanks * 0x4000).fill(0xFF);
  rom.set(raw);
  const mapper = h.mapper || 'none';

  const t = transpile(rom, h, mapper, romBanks, extra || []);

  const header = Object.assign({}, h, { romBanks });
  const code = [
    '// Generated by gb2js.js from ' + (name || 'rom') + ' (' + (h.title || 'untitled') + ')',
    "'use strict';",
    'const HEADER = ' + JSON.stringify(header, null, 2) + ';',
    'const MAPPER = ' + JSON.stringify(mapper) + ';',
    'const ROM_BANKS = ' + romBanks + ';',
    'const RAM_BANKS = ' + h.ramBanks + ';',
    "const ROM_B64 = '" + toBase64(rom) + "';",
    '',
    HELPER_FNS.map(f => f.toString()).join('\n'),
    'const HELPERS = { ' + HELPER_FNS.map(f => f.name).join(', ') + ' };',
    'const CG = (' + createCodegen.toString() + ')();',
    RUNTIME,
    '// ================= compiled basic blocks (' + t.fixed + ' fixed, ' + t.banked + ' banked) =================',
    t.code,
    RUNTIME_TAIL,
  ].join('\n');
  return { code, header, mapper, fixed: t.fixed, banked: t.banked };
}

function main() {
  const argv = process.argv.slice(2);
  let input = null, output = null, infoOnly = false;
  const extra = [];
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '-o' || a === '--out') output = argv[++i];
    else if (a === '--entry') {
      const s = argv[++i] || '';
      const [x, y] = s.includes(':') ? s.split(':') : [null, s];
      extra.push({ bank: x == null ? 1 : parseInt(x), addr: parseInt(y) });
    } else if (a === '--info') infoOnly = true;
    else if (a === '-h' || a === '--help') { usage(); return; }
    else if (!input) input = a;
    else { usage(); process.exit(1); }
  }
  if (!input) { usage(); process.exit(1); }

  const raw = fs.readFileSync(input);
  const h = parseHeader(raw);

  console.log('Title        : ' + (h.title || '(none)'));
  console.log('Cartridge    : 0x' + h.cartTypeCode.toString(16).toUpperCase().padStart(2, '0') + ' ' + h.cartTypeName +
    '  [mapper: ' + (h.mapper || 'UNSUPPORTED') + ']');
  console.log('ROM / RAM    : ' + h.romSizeKB + ' KB (' + h.romBanks + ' banks) / ' + h.ramSizeKB + ' KB (' + h.ramBanks + ' banks)');
  console.log('CGB / SGB    : 0x' + h.cgbFlag.toString(16).toUpperCase().padStart(2, '0') + ' / ' + (h.sgb ? 'yes' : 'no') +
    '   Destination: ' + h.destination + '   Version: ' + h.version);
  console.log('Checks       : logo ' + (h.logoOk ? 'ok' : 'BAD') + ', header checksum ' + (h.headerChecksumOk ? 'ok' : 'BAD') +
    ', global checksum ' + (h.globalChecksumOk ? 'ok' : 'mismatch'));
  if (!h.mapper) console.warn('WARNING: mapper not supported by the emitted runtime; ROM banking will be disabled.');
  if (h.cgbFlag === 0xC0) console.warn('WARNING: CGB-only ROM; CPU is transpiled but CGB hardware is not modelled.');
  if (infoOnly) return;

  const g = generate(raw, path.basename(input), extra);
  output = output || input.replace(/\.[^.\\/]*$/, '') + '.js';
  fs.writeFileSync(output, g.code);
  console.log('Blocks       : ' + g.fixed + ' fixed-region + ' + g.banked + ' banked');
  console.log('Wrote        : ' + output + ' (' + (g.code.length / 1024).toFixed(0) + ' KB)');
}

if (isNode && require.main === module) main();

const GB2JS_API = { parseHeader, transpile, generate, CART_TYPES };
if (typeof module !== 'undefined' && module.exports) module.exports = GB2JS_API;
else globalThis.GB2JS = GB2JS_API;
