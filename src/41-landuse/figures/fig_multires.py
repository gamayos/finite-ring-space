#!/usr/bin/env python3
"""fig_multires.py -- the multi-resolution products (T28, F7; t37_global/t28_products.npz): the three tiles of the band at 10 m (the
band), at 100 m (the register of the renormalised mean of 10 x 10 pixels, 44 x 44 blocks) and at 1.1 km (112 x 112 pixels, 4 x 4
blocks), every level under the default schema WA2b, with the number of classes. Chart-grade [approx]."""
import os, sys, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from register_common import TW, FS, plt, INK, VAL, savefig, map_colours

TILES = [('poland', 'Poland'), ('central_valley', 'Central Valley'), ('mato_grosso', 'Mato Grosso')]
P = np.load(os.path.join(VAL, 't37_global', 't28_products.npz'))
W = TW / 3 - 0.12; H = 3 * W + 0.7; fig = plt.figure(figsize=(TW, H)); cols = ['10 m, the band', '100 m, 44 × 44 blocks', '1.1 km, 4 × 4 blocks']
for r, (stem, name) in enumerate(TILES):
    T = np.load(os.path.join(VAL, 't37_global', f'product_tile_{stem}.npz')); n = int(T['size']); w10 = ((T['cls'].astype(np.uint32) << np.uint32(16)) | T['low'].astype(np.uint32))[:440, :440]
    for c, (w, label) in enumerate(((w10, cols[0]), (P[f'{stem}_100m'], cols[1]), (P[f'{stem}_1km'], cols[2]))):
        rgb, _, _ = map_colours(w.reshape(-1).astype(np.uint32), 'WA2b'); rgb = rgb.reshape(w.shape + (3,))
        ax = fig.add_axes([c * (W + 0.12) / TW + 0.02 / TW, 1 - (r + 1) * (W + 0.12) / H - 0.1 / H, W / TW, W / H]); ax.imshow(rgb, interpolation='nearest'); ax.set_xticks([]); ax.set_yticks([])
        for s in ax.spines.values(): s.set_linewidth(0.4); s.set_edgecolor(INK)
        if r == 0: ax.set_title(label, fontsize=FS - 1, loc='left', pad=2)
        ax.text(0.015, 0.985, (f'{name}\n' if c == 0 else '') + f'{len(np.unique(w >> np.uint32(16)))} classes', transform=ax.transAxes, fontsize=FS - 2, color=INK, va='top', bbox=dict(facecolor='white', edgecolor='none', pad=1.2, alpha=0.85), linespacing=1.1)
fig.text(0.02 / TW, 0.05 / H, 'the register of the renormalised block mean, encoded with the frames of record; the 10 m band cropped to the 440 × 440 pixels the blocks cover', fontsize=FS - 3, color=INK, va='bottom')
savefig(fig, 'fig_multires.pdf')
