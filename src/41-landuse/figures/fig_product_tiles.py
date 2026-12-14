#!/usr/bin/env python3
"""fig_product_tiles.py -- Figure 6: the register at 10 m on one tile of each test region, computed by the Earth Engine band
(product_band.py, T17; t37_global/product_tile_<region>.npz). Three rows, one per tile (448 x 448 pixels of 10 m about the most mixed
1 km window of T25 in the region); four columns: the Sentinel-2 2023 true colour, WorldCover 2021, the depth-2 prefixes (the first
byte: the hemisphere, the biome and L1) in the diagram palette (one hue per L1 sector, the biome as lightness), the class under the default
schema WA2b, and the support bit of the confidence layer (t18_support.py, t37_global/t18_support_tiles.npz: at depth 2 against the
register's pool, dark where the pixel's nearest census node of its prefix lies outside the prefix's 10-nearest-neighbour radius).
Chart-grade [approx]: a rendering of the banked tiles."""
import os, sys, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from register_common import TW, FS, plt, INK, VAL, OUT, savefig, map_colours, oklch_to_srgb

TILES = [('Poland', 'product_tile_poland', '50.3° N, 22.7° E'), ('Central Valley', 'product_tile_central_valley', '36.7° N, 119.9° W'), ('Mato Grosso', 'product_tile_mato_grosso', '9.1° S, 54.7° W')]
WC = {10: '#006400', 20: '#ffbb22', 30: '#ffff4c', 40: '#f096ff', 50: '#fa0000', 60: '#b4b4b4', 70: '#f0f0f0', 80: '#0064c8', 90: '#0096a0', 95: '#00cf75', 100: '#fae6a0'}

def wc_rgb(wc):
    out = np.zeros(wc.shape + (3,));
    for k, h in WC.items(): out[wc == k] = [int(h[i:i + 2], 16) / 255 for i in (1, 3, 5)]
    return out

def depth2_rgb(cls):
    """the first byte: hue by the L1 sector (sixteen round the Oklch wheel), lightness by the biome digit (eight steps), the south a step darker."""
    h = (cls >> 15) & 1; b = (cls >> 12) & 7; l1 = (cls >> 8) & 15; out = np.zeros(cls.shape + (3,))
    for hh in (0, 1):
        for bb in range(8):
            for k in range(16):
                m = (h == hh) & (b == bb) & (l1 == k)
                if m.any(): out[m] = oklch_to_srgb(0.84 - 0.05 * bb - 0.08 * hh, 0.13, 20 + 360.0 * (k + 0.5) / 16)
    return out

W = TW / 5 - 0.08; fig = plt.figure(figsize=(TW, 3 * W + 0.5)); H = 3 * W + 0.5
SUP = np.load(os.path.join(VAL, 't37_global', 't18_support_tiles.npz'))
for r, (name, stem, where) in enumerate(TILES):
    z = np.load(os.path.join(VAL, 't37_global', stem + '.npz')); cls = z['cls'].astype(np.int64); low = z['low'].astype(np.int64); n = int(z['size'])
    word = ((cls << 16) | low).astype(np.uint32); rgb, _, _ = map_colours(word.reshape(-1), 'WA2b'); rgb = rgb.reshape(n, n, 3)
    s2 = np.clip((z['s2'] - 0.01) / 0.19, 0, 1) ** (1 / 1.5)
    bit = SUP[stem.replace('product_tile_', '') + '_pool_depth2'].astype(float); sup = np.stack([0.25 + 0.7 * bit] * 3, -1)
    panels = [(s2, 'Sentinel-2 2023'), (wc_rgb(z['wc']), 'WorldCover 2021'), (depth2_rgb(cls), 'the first byte (H B L1)'), (rgb, 'the class under WA2b'), (sup, 'the support bit')]
    for c, (img, title) in enumerate(panels):
        ax = fig.add_axes([c * (W + 0.08) / TW + 0.02 / TW, 1 - (r + 1) * (W + 0.08) / H - 0.0, W / TW, W / H]); ax.imshow(img, interpolation='nearest'); ax.set_xticks([]); ax.set_yticks([])
        for s in ax.spines.values(): s.set_linewidth(0.4); s.set_edgecolor(INK)
        if r == 0: ax.set_title(title, fontsize=FS - 1, loc='left', pad=2)
        if c == 0: ax.text(0.015, 0.985, f'{name}\n{where}', transform=ax.transAxes, fontsize=FS - 2, color='white', va='top', fontweight='bold', linespacing=1.1)
        if c == 3: ax.text(0.015, 0.985, f'{len(np.unique(cls))} classes', transform=ax.transAxes, fontsize=FS - 2, color=INK, va='top', bbox=dict(facecolor='white', edgecolor='none', pad=1.2, alpha=0.85))
        if c == 4: ax.text(0.015, 0.985, f'{bit.mean():.2f} in support', transform=ax.transAxes, fontsize=FS - 2, color='white', va='top', bbox=dict(facecolor='black', edgecolor='none', pad=1.2, alpha=0.6))
fig.text(0.02 / TW, 0.012, '448 × 448 pixels of 10 m per tile, the band of product_band.py; the support bit at depth 2 against the pool (light: in support); Sentinel-2: contains modified Copernicus Sentinel data (2023); WorldCover © ESA WorldCover project 2021 (CC BY 4.0)', fontsize=FS - 3, color=INK, va='bottom')
savefig(fig, 'fig_product_tiles.pdf')
