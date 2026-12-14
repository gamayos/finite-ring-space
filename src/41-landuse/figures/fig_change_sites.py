#!/usr/bin/env python3
"""fig_change_sites.py -- the change maps at four documented sites (T28, F4's demonstration; t37_global/t28_change.npz): a row per
site, 256 x 256 pixels of 10 m about a census node with Hansen forest loss in the year named; columns: the Sentinel-2 2023 true colour,
the Hansen loss year (the site's year in red, earlier years in grey), the depth of the first changed digit 2022 -> 2023 and 2023 -> 2024
(a sequential scale from dark, the first digit, to light, the last; white where the word is unchanged). Chart-grade [approx]."""
import os, sys, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from register_common import TW, FS, plt, INK, VAL, savefig, oklch_to_srgb

SITES = [('mato_grosso_2023', 'Mato Grosso, 10.3° S 55.3° W', 23), ('mato_grosso_2024', 'Mato Grosso, 9.9° S 53.9° W', 24), ('poland_2023', 'Poland, 54.1° N 21.5° E', 23), ('central_valley_2023', 'Central Valley, 38.7° N 120.3° W', 23)]
DEPTH_COL = np.array([[1, 1, 1]] + [oklch_to_srgb(0.30 + 0.075 * k, 0.12, 300 - 25 * k) for k in range(8)])   # 0 unchanged (white), 1..8 the depth

def loss_rgb(ly, year):
    out = np.full(ly.shape + (3,), 0.96); out[(ly > 0) & (ly != year)] = [0.72, 0.72, 0.72]; out[ly == year] = [0.85, 0.1, 0.1]; return out

Z = np.load(os.path.join(VAL, 't37_global', 't28_change.npz'))
W = TW / 4 - 0.1; H = 4 * W + 1.15; fig = plt.figure(figsize=(TW, H))
cols = ['Sentinel-2 2023', 'Hansen loss year', 'first change, 2022 → 2023', 'first change, 2023 → 2024']
import json; R = json.load(open(os.path.join(VAL, 't37_global', 'product_applications.json')))['F4']
for r, (stem, title, year) in enumerate(SITES):
    panels = [Z[f'{stem}_s2'].astype(float) / 255, loss_rgb(Z[f'{stem}_loss'], year), DEPTH_COL[Z[f'{stem}_d23']], DEPTH_COL[Z[f'{stem}_d24']]]
    for c, img in enumerate(panels):
        ax = fig.add_axes([c * (W + 0.1) / TW + 0.02 / TW, 1 - (r + 1) * (W + 0.1) / H - 0.15 / H, W / TW, W / H]); ax.imshow(img, interpolation='nearest'); ax.set_xticks([]); ax.set_yticks([])
        for s in ax.spines.values(): s.set_linewidth(0.4); s.set_edgecolor(INK)
        if r == 0: ax.set_title(cols[c], fontsize=FS - 1, loc='left', pad=2)
        if c == 0: ax.text(0.015, 0.985, f'{title}\nloss in 20{year}', transform=ax.transAxes, fontsize=FS - 2, color='white', va='top', fontweight='bold', linespacing=1.1)
        if c == 1: ax.text(0.015, 0.985, f'{R[stem]["lost"]:,} pixels in 20{year}', transform=ax.transAxes, fontsize=FS - 2, color=INK, va='top', bbox=dict(facecolor='white', edgecolor='none', pad=1.2, alpha=0.85))
        if c == 2 + (year == 2024):
            s = R[stem]; ax.text(0.015, 0.985, f'depth ≤ 2: lost {s["change_depth_le2_lost"]:.2f}, never {s["change_depth_le2_never"]:.2f}', transform=ax.transAxes, fontsize=FS - 2, color=INK, va='top', bbox=dict(facecolor='white', edgecolor='none', pad=1.2, alpha=0.85))
# the depth scale
axl = fig.add_axes([0.02 / TW, 0.22 / H, 0.6, 0.42 / H]); axl.set_axis_off()
for k in range(9): axl.add_patch(plt.Rectangle((k * 0.03, 0.35), 0.03, 0.4, facecolor=DEPTH_COL[k], edgecolor=INK, linewidth=0.3)); axl.text(k * 0.03 + 0.015, 0.1, 'none' if k == 0 else str(k), ha='center', va='bottom', fontsize=FS - 3, color=INK)
axl.text(0.29, 0.5, 'the depth of the first changed digit (1 the first digit, 8 the last)', va='center', fontsize=FS - 3, color=INK); axl.set_xlim(0, 1); axl.set_ylim(0, 1)
fig.text(0.02 / TW, 0.03 / H, '256 × 256 pixels of 10 m per site; Hansen et al. global forest change v1.13 (CC BY 4.0); Sentinel-2: contains modified Copernicus Sentinel data (2023)', fontsize=FS - 3, color=INK, va='bottom')
savefig(fig, 'fig_change_sites.pdf')
