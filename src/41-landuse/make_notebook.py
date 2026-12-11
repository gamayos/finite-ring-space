#!/usr/bin/env python3
"""make_notebook.py -- writes 41-landuse.ipynb (T19): the census stage of the validation package, top to bottom on the banked data.
One cell per script, with the arguments of its execution report; the first cell fetches the banked files from their host (decision
D36) and checks their SHA-256 against data.sha256; the last compares every regenerated result with the banked one. Run from
validation/: python3 make_notebook.py. Deterministic (no timestamps; stable cell ids)."""
import json

PAPER = '41-landuse'
HOST = 'https://github.com/gamayos/finite-ring-space/releases/download/41-landuse-data-20261211'   # the release asset of the banked data (D36-b); DATA_URL in the environment overrides it
DATA = ['census_03.npz', 'census_03_2022.npz', 'census_03_2024.npz', 'external_table.npz', 'external_lucas.npz']

def md(id_, src): return dict(cell_type='markdown', id=id_, metadata={'id': id_}, source=src)
def code(id_, src): return dict(cell_type='code', id=id_, metadata={'id': id_}, execution_count=None, outputs=[], source=src)

cells = [
md('header', f"""# {PAPER}: the census run

Validation package of *A Hierarchical Land-Cover Register from EO Foundation Model Embeddings* (Akhtman, 2026). This notebook runs the census
stage of the paper's validation (`validation/README.md`, §4) top to bottom on the banked data under the frozen protocol
`reports/validation-design.md`: every cell is one script with the arguments of its execution report, and the last cell compares
what was regenerated with what the paper reports. Seed 13 throughout; chart-grade [approx] except the exact scripts named in the README.

The scripts and the small result files come with the package (`src/41-landuse/` of finite-ring-space); the banked data
(`data.sha256`, about 560 MB) are fetched by the first cell from the release asset `41-landuse-data-20261211` of finite-ring-space (or `DATA_URL` in the environment) and hash-checked. The whole run takes two to three hours
on one core, the frame fits of T11 (step 2) the longest."""),
code('setup', f"""import os, sys, subprocess, hashlib, shutil, glob, json
if not os.path.exists('class_frames.py'):   # Colab: fetch the package
    subprocess.run(['git', 'clone', '--depth', '1', 'https://github.com/gamayos/finite-ring-space.git', '/content/frs'], check=True)
    os.chdir('/content/frs/src/{PAPER}')
subprocess.run([sys.executable, '-m', 'pip', 'install', '-q', 'numpy', 'scipy', 'scikit-learn', 'matplotlib'], check=True)
DATA_URL = os.environ.get('DATA_URL', '{HOST}')   # decision D36: the host of the banked data
os.makedirs('t11_global', exist_ok=True); os.makedirs('t12_global', exist_ok=True); os.makedirs('t16_global', exist_ok=True)
want = [l.split() for l in open('data.sha256') if l.strip()]
for digest, name in want:
    if not os.path.exists(name) and not name.endswith('.json') and name not in ('nodes_global.npz', 'census_count_global.npz') and 'frames_' not in name and 'sector_frames' not in name and 'register_global' not in name:
        subprocess.run(['curl', '-sSL', '-o', name, f'{{DATA_URL}}/{{name}}'], check=True)
def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 24), b''): h.update(b)
    return h.hexdigest()
banked = {{name: digest for digest, name in want}}
for name in {DATA!r}:
    assert sha(name) == banked[name], f'{{name}}: hash differs from the banked file'
    print('banked', name)
# keep the banked results aside for the comparison of the last cell
os.makedirs('banked', exist_ok=True)
for p in glob.glob('*_global/*.json') + glob.glob('*_global/*.npz') + glob.glob('*.json') + glob.glob('../figures/*.pdf'):
    shutil.copy(p, os.path.join('banked', p.replace('/', '__').replace('..__', '')))
print('ready')"""),
md('s1', "## 1. The node file and the support table (T07, M15)"),
code('c1', "!python3 make_nodes_global.py census_03.npz nodes_global.npz\n!python3 coverage_global.py census_03.npz --out coverage_global.json"),
md('s2', "## 2. The coherence across continents (T11, E5) — the leave-one-continent-out frames"),
code('c2', "!python3 class_frames.py nodes_global.npz t11_global | tee t11_global/t11_global.log\n!python3 t11_table.py t11_global/t11_results.json coverage_global.json --json t11_global/t11_table.json | tee t11_global/t11_table.log"),
md('s3', "## 3. The frames and sectors of record (T12, C3, E2, E3)"),
code('c3', "!python3 sectors.py nodes_global.npz t12_global | tee t12_global/t12_global.log"),
md('s4', "## 4. The one-cycle form (T16, B5) and the dependence between the levels"),
code('c4', "!python3 one_cycle.py nodes_global.npz t12_global/sector_frames_global.npz t12_global/t12_results.json t16_global | tee t16_global/t16_global.log\n!python3 level_dependence.py t16_global/register_global.npz t16_global/level_dependence.json | tee t16_global/level_dependence.log"),
md('s5', "## 5. The seriation certificates (T33, C9, C10)"),
code('c5', "!python3 seriation_global.py nodes_global.npz t12_global/t12_results.json t33_global | tee t33_global/t33_global.log\n!python3 d19_certificates.py nodes_global.npz t12_global/t12_results.json t33_global | tee t33_global/d19_global.log"),
md('s6', "## 6. The second layer against Köppen–Geiger (T13, E4)"),
code('c6', "!python3 t13_koppen.py nodes_global.npz external_table.npz t11_global t11_global/t11_results.json coverage_global.json t12_global/sector_frames_global.npz t13_global | tee t13_global/t13_global.log"),
md('s7', "## 7. The external checks (T30, E10–E15)"),
code('c7', "!python3 t30_external.py --nodes nodes_global.npz --register t16_global/register_global.npz --frames t12_global/sector_frames_global.npz --folds t11_global --ext external_table.npz --lucas external_lucas.npz --out t30_global | tee t30_global/t30_global.log"),
md('s8', "## 8. The type layer and the regional rings (T14, E19)"),
code('c8', "!python3 t14_type_layer.py --nodes nodes_global.npz --register t16_global/register_global.npz --ext external_table.npz --classframes . --out t14_global | tee t14_global/t14_global.log"),
md('s9', "## 9. The crop clock and the identity test (T15, E17, Y2)"),
code('c9', "!python3 t15_clock.py --nodes nodes_global.npz --frames t12_global/sector_frames_global.npz --ext external_table.npz --classframes . --out t15_global | tee t15_global/t15_global.log\n!python3 t15_identity.py --nodes nodes_global.npz --y2022 census_03_2022.npz --y2024 census_03_2024.npz --frames t12_global/sector_frames_global.npz --ext external_table.npz --t30 t30_global --out t15_global --src 0 | tee t15_global/t15_identity_src0.log\n!python3 t15_identity.py --nodes nodes_global.npz --y2022 census_03_2022.npz --y2024 census_03_2024.npz --frames t12_global/sector_frames_global.npz --ext external_table.npz --t30 t30_global --out t15_global --src 1 | tee t15_global/t15_identity_src1.log"),
md('s10', "## 10. The baselines at the register's budget (T18, E20)"),
code('c10', "!python3 t18_baselines.py --nodes nodes_global.npz --ext external_table.npz --classframes . --out t18_global | tee t18_global/t18_global.log"),
md('s11', "## 11. The applications (T28, F2, F5, F6, F8)"),
code('c11', "!python3 t28_applications.py --nodes nodes_global.npz --register t16_global/register_global.npz --frames t12_global/sector_frames_global.npz --folds t11_global --ext external_table.npz --t13 t13_global/t13_results.json --out t28_global | tee t28_global.log"),
md('s12', "## 12. The atlas and Figure 7 (T27, F6)"),
code('c12', "import subprocess, glob\nfor f in ['fig_colour_system.py', 'fig_l2_atlas.py', 'fig_ring_wheels.py', 'fig_sector_latitude.py', 'fig_count_dimension.py', 'fig_harmonisation.py']:\n    subprocess.run([sys.executable, f], cwd='figures', check=True)"),
md('s13', "## 13. The regenerated results against the banked ones"),
code('c13', """import json, glob, os, math
def flat(d, pre=''):
    if isinstance(d, dict): return {k2: v2 for k, v in d.items() for k2, v2 in flat(v, pre + str(k) + '/').items()}
    if isinstance(d, list): return {k2: v2 for i, v in enumerate(d) for k2, v2 in flat(v, pre + str(i) + '/').items()}
    return {pre.rstrip('/'): d}
worst = 0.0; n = 0
for p in sorted(glob.glob('*_global/*.json')):
    b = os.path.join('banked', p.replace('/', '__'))
    if not os.path.exists(b): continue
    A = flat(json.load(open(p))); B = flat(json.load(open(b))); diff = 0.0; miss = 0
    for k, v in B.items():
        if k not in A: miss += 1; continue
        a = A[k]
        if isinstance(v, (int, float)) and isinstance(a, (int, float)) and not isinstance(v, bool):
            diff = max(diff, abs(a - v) / (abs(v) + 1e-9)); n += 1
        elif a != v: miss += 1
    worst = max(worst, diff); print(f'{p:40s} keys {len(B):6d} missing/changed {miss:4d} max relative difference {diff:.2e}')
print(f'{n} numeric values compared; largest relative difference {worst:.2e} (0 is byte-identical arithmetic on the same machine; the k-means and the kNN of a different BLAS move the third decimal)')
for f in sorted(glob.glob('../figures/*.pdf')):
    b = os.path.join('banked', os.path.basename(f)); print(os.path.basename(f), 'same as the manuscript' if os.path.exists(b) and sha(f) == sha(b) else 'regenerated (a PDF carries its own timestamp; compare the numbers above)')"""),
]
nb = dict(nbformat=4, nbformat_minor=5, metadata=dict(kernelspec=dict(name='python3', display_name='Python 3', language='python'), language_info=dict(name='python')), cells=cells)
json.dump(nb, open('41-landuse.ipynb', 'w'), indent=1, ensure_ascii=False)
print('written 41-landuse.ipynb', len(cells), 'cells')
