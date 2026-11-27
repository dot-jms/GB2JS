/* apu.js - Game Boy sound for gb2js (4 channels, Web Audio, no deps).
 *   const apu = GBAPU.create(window.GBRecomp);   // hooks into the core's sound registers
 *   apu.flush();                                  // call once per emulated frame
 *   GBAPU.setVolume(0..1); GBAPU.setMuted(bool); GBAPU.resume(); // resume() from a user gesture
 * Registers are applied at their exact CPU cycle; samples are rendered in between. */
(function (g) {
  'use strict';
  const CLK = 4194304, DUTY = [[0,0,0,0,0,0,0,1],[1,0,0,0,0,0,0,1],[1,0,0,0,0,1,1,1],[0,1,1,1,1,1,1,0]], DFRAC = [0.125, 0.25, 0.5, 0.75];
  let ctx = null, master = null, vol = 0.6, muted = false, nextT = 0;

  function resume() {
    if (!ctx) {
      const AC = g.AudioContext || g.webkitAudioContext;
      if (!AC) return null;
      ctx = new AC({ latencyHint: 'interactive' });
      master = ctx.createGain(); master.connect(ctx.destination); setGain();
    }
    if (ctx.state === 'suspended') ctx.resume();
    return ctx;
  }
  function setGain() { if (master) master.gain.value = muted ? 0 : vol * vol; }
  function setVolume(v) { vol = Math.max(0, Math.min(1, v)); setGain(); }
  function setMuted(b) { muted = !!b; setGain(); }

  function create(api, opts) {
    opts = opts || {};
    const m = api.mem, rt = api.rt, hooks = api.hooks;
    const legacy = !('onApu' in hooks);                                // core generated before sound support
    const BUF = 8192, bl = new Float32Array(BUF), br = new Float32Array(BUF);
    let bn = 0, sr = 48000, cps = CLK / sr, last = 0, acc = 0, fsAcc = 0, fs = 0, power = true;
    let writes = 0, peak = 0;
    let pxl = 0, pyl = 0, pxr = 0, pyr = 0;
    const sq = () => ({ on: false, dac: false, len: 0, lenEn: false, vol: 0, envT: 0, envP: 0, envUp: false, freq: 0, ph: 0, duty: 0, shadow: 0, swT: 0, swOn: false });
    let c1, c2, c3, c4;
    function initState() {
      c1 = sq(); c2 = sq();
      c3 = { on: false, dac: false, len: 0, lenEn: false, freq: 0, ph: 0 };
      c4 = { on: false, dac: false, len: 0, lenEn: false, vol: 0, envT: 0, envP: 0, envUp: false, lfsr: 0x7FFF, acc: 0, last: 0 };
    }
    initState();

    function status() { m[0xFF26] = (power ? 0x80 : 0) | 0x70 | (c1.on ? 1 : 0) | (c2.on ? 2 : 0) | (c3.on ? 4 : 0) | (c4.on ? 8 : 0); }

    function sweepCalc() {
      const n = m[0xFF10] & 7, d = c1.shadow >> n, nf = (m[0xFF10] & 8) ? c1.shadow - d : c1.shadow + d;
      if (nf > 2047) c1.on = false;
      return nf;
    }
    function env(c, reg) { const e = m[reg]; c.vol = e >> 4; c.envP = e & 7; c.envUp = !!(e & 8); c.envT = c.envP || 8; }
    function trigSq(c, regEnv, first) {
      c.on = c.dac; if (!c.len) c.len = 64; c.ph = 0; env(c, regEnv);
      if (first) {
        const p = (m[0xFF10] >> 4) & 7, n = m[0xFF10] & 7;
        c.shadow = c.freq; c.swT = p || 8; c.swOn = !!(p || n);
        if (n && sweepCalc() > 2047) c.on = false;
      }
    }
    function envClock(c) {
      if (!c.on || !c.envP) return;
      if (--c.envT <= 0) { c.envT = c.envP; if (c.envUp) { if (c.vol < 15) c.vol++; } else if (c.vol > 0) c.vol--; }
    }
    function seq() {
      if (!(fs & 1)) {
        for (const c of [c1, c2, c3, c4]) if (c.lenEn && c.len > 0 && --c.len === 0) c.on = false;
      }
      if (fs === 2 || fs === 6) {
        if (c1.swT > 0 && --c1.swT === 0) {
          const p = (m[0xFF10] >> 4) & 7; c1.swT = p || 8;
          if (c1.swOn && p) {
            const nf = sweepCalc();
            if (nf <= 2047 && (m[0xFF10] & 7)) { c1.shadow = nf; c1.freq = nf; m[0xFF13] = nf & 255; m[0xFF14] = (m[0xFF14] & 0xF8) | (nf >> 8); sweepCalc(); }
          }
        }
      }
      if (fs === 7) { envClock(c1); envClock(c2); envClock(c4); }
      fs = (fs + 1) & 7;
    }

    function sample() {
      fsAcc += cps; while (fsAcc >= 8192) { fsAcc -= 8192; seq(); }
      if (bn >= BUF) return;
      if (!power) { bl[bn] = br[bn] = 0; bn++; return; }
      let o1 = 0, o2 = 0, o3 = 0, o4 = 0, c, per;
      for (let k = 0; k < 2; k++) {
        c = k ? c2 : c1;
        if (!c.on) continue;
        per = (2048 - c.freq) * 32;
        let v;
        if (per < cps * 2) v = DFRAC[c.duty];                         // ultrasonic: use average level (avoids aliasing)
        else { c.ph = (c.ph + cps / (per / 8)) % 8; v = DUTY[c.duty][c.ph | 0]; }
        if (k) o2 = v * c.vol / 15; else o1 = v * c.vol / 15;
      }
      if (c3.on && c3.dac) {
        const sh = [4, 0, 1, 2][(m[0xFF1C] >> 5) & 3];
        if (sh < 4) {
          per = (2048 - c3.freq) * 2;
          let n;
          if (per * 32 < cps * 2) n = 7.5;
          else { c3.ph = (c3.ph + cps / per) % 32; const i = c3.ph | 0, b = m[0xFF30 + (i >> 1)]; n = (i & 1) ? b & 15 : b >> 4; }
          o3 = (n >> sh) / 15;
        }
      }
      if (c4.on) {
        const p = m[0xFF22], s = p >> 4, rr = p & 7;
        if (s < 14) {
          c4.acc += cps / ((rr ? rr * 16 : 8) << s);
          let cnt = 0, sum = 0, l = c4.lfsr;
          while (c4.acc >= 1) {
            c4.acc -= 1;
            const x = (l & 1) ^ ((l >> 1) & 1);
            l = (l >> 1) | (x << 14);
            if (p & 8) l = (l & ~64) | (x << 6);
            sum += (l & 1) ? 0 : 1; cnt++;
          }
          c4.lfsr = l;
          if (cnt) c4.last = sum / cnt;
        }
        o4 = c4.last * c4.vol / 15;
      }
      const pan = m[0xFF25], nr50 = m[0xFF24];
      let L = 0, R = 0;
      if (pan & 0x10) L += o1; if (pan & 0x20) L += o2; if (pan & 0x40) L += o3; if (pan & 0x80) L += o4;
      if (pan & 0x01) R += o1; if (pan & 0x02) R += o2; if (pan & 0x04) R += o3; if (pan & 0x08) R += o4;
      L *= (((nr50 >> 4) & 7) + 1) / 8 * 0.25; R *= ((nr50 & 7) + 1) / 8 * 0.25;
      const yl = L - pxl + 0.996 * pyl, yr = R - pxr + 0.996 * pyr;   // DC blocker (channels are unipolar)
      pxl = L; pyl = yl; pxr = R; pyr = yr;
      if (yl > peak) peak = yl; else if (-yl > peak) peak = -yl;
      bl[bn] = yl; br[bn] = yr; bn++;
    }

    function advance(to) {
      if (to < last) { last = to; acc = 0; }
      acc += to - last; last = to;
      while (acc >= cps) { acc -= cps; sample(); }
      status();
    }

    hooks.onApuPre = function () { advance(rt.cycles); };
    hooks.onApu = function (a, v) {
      writes++;
      if (a === 0xFF26) {
        const on = !!(v & 0x80);
        if (!on && power) { for (let i = 0xFF10; i <= 0xFF25; i++) m[i] = 0; initState(); }
        power = on; status(); return;
      }
      if (a >= 0xFF30) return;                                         // wave RAM is read live
      if (!power && a <= 0xFF25) { m[a] = 0; return; }
      switch (a) {
        case 0xFF11: c1.duty = v >> 6; c1.len = 64 - (v & 63); break;
        case 0xFF12: c1.dac = (v & 0xF8) !== 0; if (!c1.dac) c1.on = false; break;
        case 0xFF13: c1.freq = (c1.freq & 0x700) | v; break;
        case 0xFF14: c1.freq = (c1.freq & 0xFF) | ((v & 7) << 8); c1.lenEn = !!(v & 0x40); if (v & 0x80) trigSq(c1, 0xFF12, true); break;
        case 0xFF16: c2.duty = v >> 6; c2.len = 64 - (v & 63); break;
        case 0xFF17: c2.dac = (v & 0xF8) !== 0; if (!c2.dac) c2.on = false; break;
        case 0xFF18: c2.freq = (c2.freq & 0x700) | v; break;
        case 0xFF19: c2.freq = (c2.freq & 0xFF) | ((v & 7) << 8); c2.lenEn = !!(v & 0x40); if (v & 0x80) trigSq(c2, 0xFF17, false); break;
        case 0xFF1A: c3.dac = !!(v & 0x80); if (!c3.dac) c3.on = false; break;
        case 0xFF1B: c3.len = 256 - v; break;
        case 0xFF1D: c3.freq = (c3.freq & 0x700) | v; break;
        case 0xFF1E:
          c3.freq = (c3.freq & 0xFF) | ((v & 7) << 8); c3.lenEn = !!(v & 0x40);
          if (v & 0x80) { c3.on = c3.dac; if (!c3.len) c3.len = 256; c3.ph = 0; }
          break;
        case 0xFF20: c4.len = 64 - (v & 63); break;
        case 0xFF21: c4.dac = (v & 0xF8) !== 0; if (!c4.dac) c4.on = false; break;
        case 0xFF23:
          c4.lenEn = !!(v & 0x40);
          if (v & 0x80) { c4.on = c4.dac; if (!c4.len) c4.len = 64; env(c4, 0xFF21); c4.lfsr = 0x7FFF; c4.acc = 0; }
          break;
      }
      status();
    };
    hooks.onReset = function () {
      initState(); power = true; last = 0; acc = 0; fsAcc = 0; fs = 0; bn = 0; pxl = pyl = pxr = pyr = 0;
      m[0xFF24] = 0x77; m[0xFF25] = 0xF3; m[0xFF11] = 0xBF; m[0xFF12] = 0xF3; c1.dac = true; c1.duty = 2; status();
    };
    hooks.onReset();

    // keep NR52's channel bits fresh for games that poll them
    if (!api._apuHooked) {
      api._apuHooked = true;
      const prev = hooks.onScanline;
      hooks.onScanline = function (y) { prev(y); if (!(y & 7)) advance(rt.cycles); };
    }

    return {
      flush: function () {
        advance(rt.cycles);
        if (opts.sink) { opts.sink(bl, br, bn); bn = 0; return; }
        if (ctx && ctx.state === 'suspended') ctx.resume();
        if (!ctx || ctx.state !== 'running' || !bn) { bn = 0; return; }
        if (sr !== ctx.sampleRate) { sr = ctx.sampleRate; cps = CLK / sr; bn = 0; return; }
        const now = ctx.currentTime;
        if (nextT < now + 0.01) nextT = now + 0.06;                    // underrun: re-prime with ~60 ms of latency
        if (nextT > now + 0.3) { bn = 0; return; }                     // running ahead: drop
        const buf = ctx.createBuffer(2, bn, sr);
        buf.getChannelData(0).set(bl.subarray(0, bn)); buf.getChannelData(1).set(br.subarray(0, bn));
        const src = ctx.createBufferSource(); src.buffer = buf; src.connect(master); src.start(nextT);
        nextT += bn / sr; bn = 0;
      },
      legacy: legacy,
      debug: function () { const d = 'snd ' + (ctx ? ctx.state : 'no-ctx') + ' w' + writes + ' pk' + peak.toFixed(2) + ' ch' + (m[0xFF26] & 15).toString(2).padStart(4, '0') + ' nr50/51 ' + m[0xFF24].toString(16) + '/' + m[0xFF25].toString(16); peak = 0; return d; },
      suspend: function () { if (ctx && ctx.state === 'running') ctx.suspend(); },
      resume: resume
    };
  }

  const out = { create: create, resume: resume, setVolume: setVolume, setMuted: setMuted };
  if (typeof module !== 'undefined' && module.exports) module.exports = out; else g.GBAPU = out;
})(typeof globalThis !== 'undefined' ? globalThis : this);
