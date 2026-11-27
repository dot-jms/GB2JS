/**
 * ppu.js - Game Boy (DMG) PPU renderer + joypad binding for the runtime emitted by gb2js.js
 *
 *   const ppu = GBPPU.create(canvas, window.GBRecomp);   // installs hooks.onScanline / onVBlank
 *   GBPPU.bindKeys(window.GBRecomp, window);             // arrows + Z/X (+Enter/Shift) -> 0xFF00 joypad
 *   api.runCycles(70224); ppu.present();                 // once per frame (~59.73 Hz)
 *
 * Reads straight from the emulated 64KB bus (api.mem):
 *   0x8000-0x97FF tile data   0x9800-0x9FFF tile maps   0xFE00-0xFE9F OAM
 *   0xFF40-0xFF4B LCD registers (LCDC, SCY/SCX, BGP, OBP0/1, WY/WX)
 * Layers: background, window (with its internal line counter) and 8x8/8x16 sprites.
 *
 * Lines are drawn into a back buffer as 2-bit shades via hooks.onScanline (so mid-frame
 * SCX/SCY/palette changes show up), and the finished frame is swapped to the front buffer
 * at VBlank, so presenting never shows a torn frame. If the runtime has no onScanline
 * hook, the whole frame is rendered at VBlank instead.
 */
(function (global) {
  'use strict';

  const W = 160, H = 144;
  const PALETTES = {
    green: [0xE0F8D0, 0x88C070, 0x346856, 0x081820],
    classic: [0x9BBC0F, 0x8BAC0F, 0x306230, 0x0F380F],
    gray: [0xFFFFFF, 0xAAAAAA, 0x555555, 0x000000],
  };
  // 0xRRGGBB -> little-endian RGBA word (0xAABBGGRR)
  const abgr = rgb => (0xFF000000 | ((rgb & 0xFF) << 16) | (rgb & 0xFF00) | ((rgb >> 16) & 0xFF)) >>> 0;

  function create(canvas, api, options) {
    options = options || {};
    canvas.width = W; canvas.height = H;
    const ctx = canvas.getContext('2d');
    const img = ctx.createImageData(W, H);
    const px32 = new Uint32Array(img.data.buffer);
    const back = new Uint8Array(W * H);       // shades (0-3) of the frame being drawn
    const front = new Uint8Array(W * H);      // last completed frame
    const bgIdx = new Uint8Array(W);          // BG/window colour index per pixel on the current line
    const claimed = new Uint8Array(W);
    const mem = api.mem, hooks = api.hooks;
    let lut = null, dirty = true, blank = false, winLine = 0, lines = 0;

    function setPalette(name) {
      lut = (PALETTES[name] || PALETTES.green).map(abgr);
      dirty = true;
    }
    setPalette(options.palette);

    // colour index (0-3) of pixel column px in the 256x256 map row starting at mapRow
    function bgPixel(mapRow, px, fy, unsigned) {
      const tile = mem[mapRow + (px >> 3)];
      const a = (unsigned ? 0x8000 + (tile << 4) : 0x9000 + (((tile << 24) >> 24) << 4)) + fy;
      const bit = 7 - (px & 7);
      return (((mem[a + 1] >> bit) & 1) << 1) | ((mem[a] >> bit) & 1);
    }

    function renderLine(y) {
      const lcdc = mem[0xFF40], row = y * W;
      if (!(lcdc & 0x80)) { back.fill(0, row, row + W); return; }
      const bgp = mem[0xFF47], unsigned = (lcdc & 0x10) !== 0;

      if (lcdc & 0x01) {                                           // background
        const py = (y + mem[0xFF42]) & 255, scx = mem[0xFF43];
        const mrow = ((lcdc & 0x08) ? 0x9C00 : 0x9800) + ((py >> 3) << 5), fy = (py & 7) << 1;
        for (let x = 0; x < W; x++) {
          const c = bgPixel(mrow, (x + scx) & 255, fy, unsigned);
          bgIdx[x] = c; back[row + x] = (bgp >> (c << 1)) & 3;
        }
        const wx = mem[0xFF4B] - 7;
        if ((lcdc & 0x20) && y >= mem[0xFF4A] && wx < W) {         // window
          const mrow2 = ((lcdc & 0x40) ? 0x9C00 : 0x9800) + ((winLine >> 3) << 5), fy2 = (winLine & 7) << 1;
          for (let x = Math.max(wx, 0); x < W; x++) {
            const c = bgPixel(mrow2, x - wx, fy2, unsigned);
            bgIdx[x] = c; back[row + x] = (bgp >> (c << 1)) & 3;
          }
          winLine++;
        }
      } else { bgIdx.fill(0); back.fill(0, row, row + W); }

      if (lcdc & 0x02) {                                           // sprites (OAM)
        const h = (lcdc & 0x04) ? 16 : 8, list = [];
        for (let i = 0; i < 40 && list.length < 10; i++) {         // 10 sprites per line, OAM order
          const sy = mem[0xFE00 + (i << 2)] - 16;
          if (y >= sy && y < sy + h) list.push(i);
        }
        if (list.length) {
          // DMG priority: smaller X wins, ties go to the lower OAM index
          list.sort((a, b) => (mem[0xFE01 + (a << 2)] - mem[0xFE01 + (b << 2)]) || (a - b));
          claimed.fill(0);
          const obp0 = mem[0xFF48], obp1 = mem[0xFF49];
          for (const i of list) {
            const o = 0xFE00 + (i << 2), sx = mem[o + 1] - 8, flags = mem[o + 3];
            let line = y - (mem[o] - 16);
            if (flags & 0x40) line = h - 1 - line;                 // Y flip
            let tile = mem[o + 2];
            if (h === 16) tile = (tile & 0xFE) | (line >> 3);
            const a = 0x8000 + (tile << 4) + ((line & 7) << 1);
            const lo = mem[a], hi = mem[a + 1], pal = (flags & 0x10) ? obp1 : obp0;
            for (let k = 0; k < 8; k++) {
              const x = sx + k;
              if (x < 0 || x >= W || claimed[x]) continue;
              const bit = (flags & 0x20) ? k : 7 - k;              // X flip
              const c = (((hi >> bit) & 1) << 1) | ((lo >> bit) & 1);
              if (!c) continue;                                    // colour 0 = transparent
              claimed[x] = 1;
              if ((flags & 0x80) && bgIdx[x]) continue;            // behind BG colours 1-3
              back[row + x] = (pal >> (c << 1)) & 3;
            }
          }
        }
      }
    }

    hooks.onScanline = function (y) { lines++; renderLine(y); };
    hooks.onVBlank = function () {
      if (lines === 0) for (let y = 0; y < H; y++) renderLine(y);  // runtime without a scanline hook
      lines = 0; winLine = 0;
      front.set(back); dirty = true; blank = false;
    };

    // Call once per animation frame: converts shades to RGBA and blits only when something changed.
    function present() {
      if (!(mem[0xFF40] & 0x80) && !blank) {                       // LCD off: blank (white) screen
        front.fill(0); back.fill(0); blank = true; dirty = true; winLine = 0;
      }
      if (!dirty) return;
      for (let i = 0; i < W * H; i++) px32[i] = lut[front[i]];
      ctx.putImageData(img, 0, 0);
      dirty = false;
    }
    function clear() { front.fill(0); back.fill(0); lines = 0; winLine = 0; blank = false; dirty = true; }

    return { renderLine, present, setPalette, clear, frame: front, palettes: Object.keys(PALETTES) };
  }

  // Joypad bits expected by api.setKeys(): Right Left Up Down = bits 0-3, A B Select Start = bits 4-7
  const KEYMAP = {
    ArrowRight: 0x01, ArrowLeft: 0x02, ArrowUp: 0x04, ArrowDown: 0x08,
    KeyX: 0x10, KeyZ: 0x20,                                        // X = A, Z = B
    ShiftLeft: 0x40, ShiftRight: 0x40, Backspace: 0x40,            // Select
    Enter: 0x80,                                                   // Start
  };

  function bindKeys(api, target) {
    let mask = 0;
    function update(e, down) {
      const bit = KEYMAP[e.code];
      if (!bit) return;
      e.preventDefault();                                          // keep arrows/Enter from scrolling or clicking
      if (e.repeat) return;
      const was = mask;
      mask = down ? (mask | bit) : (mask & ~bit);
      if (mask === was) return;
      api.setKeys(mask);                                           // recomputes the 0xFF00 register
      if (down) api.mem[0xFF0F] |= 0x10;                           // request the joypad interrupt (IF bit 4)
    }
    target.addEventListener('keydown', e => update(e, true));
    target.addEventListener('keyup', e => update(e, false));
    target.addEventListener('blur', () => { mask = 0; api.setKeys(0); });
    return {
      press(bit) { mask |= bit; api.setKeys(mask); },
      release(bit) { mask &= ~bit; api.setKeys(mask); },
    };
  }

  const GBPPU = { create, bindKeys, PALETTES, KEYMAP, WIDTH: W, HEIGHT: H };
  if (typeof module !== 'undefined' && module.exports) module.exports = GBPPU;
  else global.GBPPU = GBPPU;
})(typeof window !== 'undefined' ? window : globalThis);
