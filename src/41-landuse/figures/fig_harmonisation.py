"""fig_harmonisation.py -- F6 of the applications (T28) on the register of record (13 December 2026): WorldCover against Dynamic World
2023 on the nodes WorldCover calls trees. Top: the tree nodes of the census, grey where Dynamic World also reads trees, coloured by
their class under the default visualisation schema WA2b (colour_schemes.py) where it reads something else. Bottom
left: for each Dynamic World label with at least forty such nodes in the north, the share of those nodes within one sector of the
label's mean sector on the northern biome ring against the same share among the agreeing nodes; the mean sector and the resultant
printed above the bar. Bottom right: the effective number of depth-2 prefixes (2^H) the label's nodes occupy, against the agreeing nodes'
(register_applications.json, F6). Chart-grade [approx]. Output: figures/fig_harmonisation.pdf."""
import json
import numpy as np
from register_common import *

R = load_record(); model = R['model']
F = np.load(os.path.join(VAL, 't37_global', 'f6_tree_register.npz')); res = json.load(open(os.path.join(VAL, 't37_global', 'register_applications.json')))['F6']['tree']
lon, lat, ag, dw, hemi, dig = F['lon'], F['lat'], F['agree'], F['dw'], F['hemi'].astype(int), F['digits'].astype(int)
def nidx(a, b): return np.round((a - 0.1) / 0.2).astype(np.int64) * 100000 + np.round((b - 0.1) / 0.2).astype(np.int64)
pos = {int(v): i for i, v in enumerate(nidx(R['lon'], R['lat']))}; iw = np.array([pos[int(v)] for v in nidx(lon, lat)])
rgb_all, by, tables = map_colours(R['word'][iw]); colour = rgb_all[~ag]
MAP_H = TW * 144 / 360; BAR_H = 1.5; TOP = 0.06; GAP = 0.3; BOT = 0.58; H = TOP + MAP_H + GAP + BAR_H + BOT
fig = plt.figure(figsize=(TW, H))
ax = fig.add_axes([0.0, (BOT + BAR_H + GAP) / H, 1.0, MAP_H / H])
ax.scatter(lon[ag], lat[ag], s=0.35, c='#c8c8c8', marker='s', linewidths=0, rasterized=True)
ax.scatter(lon[~ag], lat[~ag], s=1.4, c=colour, marker='s', linewidths=0, rasterized=True)
ax.set_xlim(-180, 180); ax.set_ylim(-60, 84); ax.set_xticks([]); ax.set_yticks([])
for sp in ax.spines.values(): sp.set_color(GRID)
# the key: the five anchors of WA2b at the middle of their regions (saturation 0.8, value 0.9) and the free ranges
from colour_schemes import hsv_to_rgb as _hsv
key = [('tree', 122.5, 0.8), ('water', 215, 0.8), ('built', 0, 0.8), ('bare', 50, 0.8), ('snow', 220, 0.54), ('free', 77.5, 0.8), ('free', 290, 0.8)]
for i, (nm, hd, s) in enumerate(key):
    ax.add_patch(plt.Rectangle((-176 + 25 * i, -57), 6, 7, facecolor=_hsv(np.array([hd / 360]), np.array([s]), np.array([0.9]))[0], edgecolor='none')); ax.text(-176 + 25 * i + 7.5, -53.5, nm, fontsize=FS - 1.5, color=INK, va='center')
ax.text(-176, -45, 'the anchors of WA2b; the free ranges hold the other content', fontsize=FS - 1, color=INK, va='bottom')
labs = [k for k in ('snow', 'built', 'crops', 'shrub', 'grass', 'water', 'bare') if k in res['labels'] and 'N' in res['labels'][k]['biome_ring']]
x = np.arange(len(labs)); w = 0.38
ax2 = fig.add_axes([0.075, BOT / H, 0.50, BAR_H / H])
dd = [res['labels'][k]['biome_ring']['N']['within_one_sector'] for k in labs]; aa = [res['labels'][k]['biome_ring']['N']['agreeing_within_one_sector'] for k in labs]
ax2.bar(x - w / 2, dd, w, color=INK, edgecolor='none', label='nodes Dynamic World calls the label')
ax2.bar(x + w / 2, aa, w, color='#b0b0b0', edgecolor='none', label='nodes it calls trees')
ax2.set_xticks(x); ax2.set_xticklabels([f"{k}\n{res['labels'][k]['biome_ring']['N']['n']:,}" for k in labs], fontsize=FS - 1.5)
for i, k in enumerate(labs):
    b = res['labels'][k]['biome_ring']['N']; ax2.text(i - w / 2, dd[i] + 0.02, f"{b['mean_sector']:.1f}\nR {b['resultant']:.2f}", fontsize=FS - 1.5, ha='center', va='bottom', color=INK)
ax2.set_ylim(0, 1.55); ax2.set_yticks([0, 0.5, 1.0]); ax2.tick_params(labelsize=FS)
ax2.set_xlabel('the Dynamic World 2023 label of the node, and the northern count', fontsize=FS)
ax2.set_ylabel('share within one sector of the\nlabel\'s mean sector, biome ring N', fontsize=FS)
ax2.legend(fontsize=FS - 1, frameon=False, loc='upper right', ncol=1, bbox_to_anchor=(1.0, 1.02))
for sp in ('top', 'right'): ax2.spines[sp].set_visible(False)
ax3 = fig.add_axes([0.655, BOT / H, 0.335, BAR_H / H])
labs3 = [k for k in ('snow', 'built', 'crops', 'shrub', 'grass', 'water', 'bare') if k in res['labels']]
x3 = np.arange(len(labs3)); eff = [res['labels'][k]['depth']['2']['effective_prefixes'] for k in labs3]; eff_ag = res['labels'][labs3[0]]['depth']['2']['agreeing_effective_prefixes']
ax3.bar(x3, eff, 0.6, color='#9a9a9a', edgecolor='none')
ax3.axhline(eff_ag, color=INK, linewidth=0.8, linestyle='--'); ax3.text(len(labs3) - 0.5, eff_ag + 1.5, f'agreeing nodes: {eff_ag:.0f}', fontsize=FS - 1, ha='right', va='bottom', color=INK)
for i, k in enumerate(labs3): ax3.text(i, eff[i] + 1.5, res['labels'][k]['depth']['2']['modal_prefix'], fontsize=FS - 1.5, ha='center', va='bottom', color=INK)
ax3.set_xticks(x3); ax3.set_xticklabels(labs3, fontsize=FS - 1.5, rotation=35, ha='right', rotation_mode='anchor'); ax3.tick_params(labelsize=FS)
ax3.set_ylim(0, eff_ag * 1.25); ax3.set_ylabel('effective number of\ndepth-2 prefixes', fontsize=FS)
ax3.set_xlabel('the label; its modal prefix above', fontsize=FS)
for sp in ('top', 'right'): ax3.spines[sp].set_visible(False)
fig.savefig(os.path.join(OUT, 'fig_harmonisation.pdf')); print('written', os.path.join(OUT, 'fig_harmonisation.pdf'))
