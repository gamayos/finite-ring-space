"""fig_register_atlas.py -- the register of record under the default visualisation schema WA2b (T27; T37 stage H, 13 December 2026,
decisions D58-a and D59-a). Top: every labelled census node as its 0.2-degree cell in the colour of its class, the world at text
width. Middle: the European window (a) and the Poland box (b), each at its own scale. Bottom (c): the 10 m validation window at
Kornik (52.245 N, 17.09 E; 256 x 256 pixels, 2.56 km): the Esri World Imagery basemap (zoom_esri.py), WorldCover 2021 in its legend
colours, and the register at 10 m under WA2b, every pixel's embedding encoded with the frames of record (zoom_export.py,
t37_global/zoom_kornik_register.npz). The colours come from colour_schemes.render on the tables of t37_global/colour_wheels.json.
Chart-grade [approx]. Output: figures/fig_register_atlas.pdf."""
import json
import numpy as np
from PIL import Image
from matplotlib.patheffects import withStroke
from register_common import *

HALO = [withStroke(linewidth=2.6, foreground='white')]   # the letters and the outlines over the coloured cells: black on a white halo

R = load_record(); rgb, by, tables = map_colours(R['word']); lon, lat = R['lon'], R['lat']
def raster(x0, x1, y0, y1):
    """the census nodes as an image of 0.2-degree cells over the window, white where no labelled node."""
    nx, ny = int(round((x1 - x0) / 0.2)), int(round((y1 - y0) / 0.2)); img = np.ones((ny, nx, 3))
    m = (lon >= x0) & (lon < x1) & (lat >= y0) & (lat < y1); ix = np.floor((lon[m] - x0) / 0.2).astype(int).clip(0, nx - 1); iy = np.floor((lat[m] - y0) / 0.2).astype(int).clip(0, ny - 1)
    img[ny - 1 - iy, ix] = rgb[m]; return img
Z = np.load(os.path.join(VAL, 'zoom_kornik.npz')); ZR = np.load(os.path.join(VAL, 't37_global', 'zoom_kornik_register.npz'))
esri = np.asarray(Image.open(os.path.join(VAL, 'zoom_kornik_esri.png'))); attribution = json.load(open(os.path.join(VAL, 'zoom_kornik_esri.json')))['attribution']
LEGEND = {10: '006400', 20: 'ffbb22', 30: 'ffff4c', 40: 'f096ff', 50: 'fa0000', 60: 'b4b4b4', 70: 'f0f0f0', 80: '0064c8', 90: '0096a0', 95: '00cf75', 100: 'fae6a0'}
wc_rgb = np.zeros(Z['wc'].shape + (3,), np.uint8)
for k, hx in LEGEND.items(): wc_rgb[Z['wc'] == k] = [int(hx[i:i + 2], 16) for i in (0, 2, 4)]
clat, clon = Z['centre']

MAP_H = TW * 144 / 360; INS_H = 2.45; ZOOM_H = 2.0; GAP = 0.28; H = MAP_H + GAP + INS_H + GAP + ZOOM_H
fig = plt.figure(figsize=(TW, H))
def frame(ax):
    ax.set_xticks([]); ax.set_yticks([])
    for sp in ax.spines.values(): sp.set_color(GRID)
# top: the world
ax = fig.add_axes([0.0, (ZOOM_H + GAP + INS_H + GAP) / H, 1.0, MAP_H / H]); ax.imshow(raster(-180, 180, -60, 84), extent=(-180, 180, -60, 84), interpolation='nearest', aspect='auto'); frame(ax)
ax.add_patch(plt.Rectangle((-10, 36), 50, 35, fill=False, edgecolor=INK, linewidth=0.7, path_effects=HALO)); ax.text(-8.5, 72, 'a', fontsize=FS, fontweight='bold', color=INK, va='bottom', path_effects=HALO)
# middle: the insets
wE = INS_H * 50 / 35 / 1.6 / TW; wP = INS_H * 10.5 / 6 / 1.6 / TW; g = (1.0 - wE - wP) / 3; y_ins = (ZOOM_H + GAP) / H
axE = fig.add_axes([g, y_ins, wE, INS_H / H]); axE.imshow(raster(-10, 40, 36, 71), extent=(-10, 40, 36, 71), interpolation='nearest', aspect=1.6); frame(axE)
axE.add_patch(plt.Rectangle((14, 49), 10.5, 6, fill=False, edgecolor=INK, linewidth=0.7, path_effects=HALO)); axE.set_title('a  Europe', fontsize=FS - 1, loc='left', pad=2); axE.text(14.4, 55.3, 'b', fontsize=FS - 1, fontweight='bold', color=INK, va='bottom', path_effects=HALO)
axP = fig.add_axes([2 * g + wE, y_ins, wP, INS_H / H]); axP.imshow(raster(14, 24.5, 49, 55), extent=(14, 24.5, 49, 55), interpolation='nearest', aspect=1.6); frame(axP)
axP.set_title('b  the Poland box', fontsize=FS - 1, loc='left', pad=2)
axP.plot([clon], [clat], marker='o', markersize=7, markerfacecolor='none', markeredgecolor=INK, markeredgewidth=0.9, path_effects=HALO); axP.text(clon + 0.25, clat + 0.15, 'c', fontsize=FS - 1, fontweight='bold', color=INK, path_effects=HALO)
# bottom: the 10 m window
wZ = ZOOM_H / TW; g3 = (1.0 - 3 * wZ) / 4
for i, (img, title) in enumerate(((esri, 'c  Esri World Imagery'), (wc_rgb, 'WorldCover 2021'), (ZR['rgb_wa2b'], 'the register at 10 m, WA2b'))):
    ax = fig.add_axes([g3 + i * (wZ + g3), 0.0, wZ, ZOOM_H / H]); ax.imshow(img, interpolation='nearest'); frame(ax); ax.set_title(title, fontsize=FS - 1, loc='left', pad=2)
fig.text(g3, -0.012, f'c: {attribution}; 256 × 256 pixels of 10 m at 52.245° N, 17.09° E', fontsize=FS - 3, color=INK, va='top')
savefig(fig, 'fig_register_atlas.pdf')
