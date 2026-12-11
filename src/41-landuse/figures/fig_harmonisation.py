"""fig_harmonisation.py -- F6 of the applications (T28): WorldCover against Dynamic World 2023 read on the tree ring. Top: the tree-class
census nodes, those Dynamic World 2023 also calls trees in grey, those it calls something else coloured by their L2 sector under the frame
of record (the hues of atlas_common; the tree ring is an arc); the counts are in the manuscript's caption, the panel carries no title. Bottom: for each Dynamic World label with at least forty such nodes, the
share of the disagreeing nodes within one sector of the label's mean sector against the same share among the agreeing nodes, the mean
sector and resultant printed (t28_global/t28_results.json, F6). Chart-grade [approx]. Output: figures/fig_harmonisation.pdf."""
import json
import numpy as np
from atlas_common import *

F = np.load(os.path.join(VAL, 't28_global', 'f6_tree_dw.npz')); res = json.load(open(os.path.join(VAL, 't28_global', 't28_results.json')))['F6']['tree']
fr = load_frames()[10]; cols = sector_colours(fr['arc'])
lon, lat, sec, ag, dw = F['lon'], F['lat'], F['sector'], F['agree'], F['dw']
# the map spans the text width exactly at equal aspect (360 x 144 degrees); the bars below it; no empty margin
MAP_H = TW * 144 / 360; BAR_H = 1.5; TOP = 0.06; GAP = 0.3; BOT = 0.58; H = TOP + MAP_H + GAP + BAR_H + BOT
fig = plt.figure(figsize=(TW, H))
ax = fig.add_axes([0.0, (BOT + BAR_H + GAP) / H, 1.0, MAP_H / H])
ax.scatter(lon[ag], lat[ag], s=0.35, c='#c8c8c8', marker='s', linewidths=0, rasterized=True)
ax.scatter(lon[~ag], lat[~ag], s=1.4, c=cols[np.clip(np.floor(sec[~ag]).astype(int), 0, B2 - 1)], marker='s', linewidths=0, rasterized=True)
ax.set_xlim(-180, 180); ax.set_ylim(-60, 84); ax.set_xticks([]); ax.set_yticks([])
for sp in ax.spines.values(): sp.set_color(GRID)
for k in range(B2): ax.add_patch(plt.Rectangle((-176 + 9 * k, -57), 8.4, 9, facecolor=cols[k], edgecolor='none'))
ax.text(-176, -44, 'sector 0', fontsize=FS - 1, color=INK, va='bottom'); ax.text(-176 + 9 * B2 - 1, -44, '11', fontsize=FS - 1, color=INK, va='bottom', ha='right')
# bottom: the disagreeing labels on the ring
ax2 = fig.add_axes([0.108, BOT / H, 0.882, BAR_H / H])
labs = [k for k in ('snow', 'built', 'crops', 'shrub', 'grass', 'bare', 'water', 'flooded') if k in res['labels']]
x = np.arange(len(labs)); w = 0.38
d = [res['labels'][k]['within_one_sector'] for k in labs]; a = [res['labels'][k]['agreeing_within_one_sector'] for k in labs]
ax2.bar(x - w / 2, d, w, color=[cols[int(res['labels'][k]['mean_sector']) % B2] for k in labs], edgecolor='none', label='nodes Dynamic World calls the label')
ax2.bar(x + w / 2, a, w, color='#b0b0b0', edgecolor='none', label='nodes it calls trees')
ax2.set_xticks(x); ax2.set_xticklabels([f"{k}\nn = {res['labels'][k]['n']:,}" for k in labs], fontsize=FS - 1)
for i, k in enumerate(labs):
    ax2.text(i - w / 2, d[i] + 0.02, f"sector {res['labels'][k]['mean_sector']:.1f}\nR {res['labels'][k]['resultant']:.2f}", fontsize=FS - 1, ha='center', va='bottom', color=INK)
ax2.set_ylim(0, 1.3); ax2.set_yticks([0, 0.5, 1.0]); ax2.tick_params(labelsize=FS)
ax2.set_xlabel('the Dynamic World 2023 label of the node', fontsize=FS)
ax2.set_ylabel('share within one sector\nof the label\'s mean sector', fontsize=FS)
ax2.legend(fontsize=FS - 1, frameon=False, loc='upper right', ncol=2)
for sp in ('top', 'right'): ax2.spines[sp].set_visible(False)
fig.savefig(os.path.join(OUT, 'fig_harmonisation.pdf')); print('written', os.path.join(OUT, 'fig_harmonisation.pdf'))
