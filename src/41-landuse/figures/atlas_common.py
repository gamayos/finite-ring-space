"""atlas_common.py -- the one colour system of the 41-landuse atlas (Definition 7.1 of the manuscript, ledger B6; task T27, V1) and
the shared loaders. The ring digit is a cyclic hue: the ten sectors of a circle take ten hues round the full wheel; the sectors
of an arc take an open range of hues (the arc's gap is left without a hue); the next digit is the saturation; the class is the base
symbol. Every figure is drawn at the manuscript's text width with its type at 8pt (annotations 7pt), below the 11pt text, so that it is included unscaled. Hues are stepped in a lightness-balanced wheel (constant chroma and lightness in the Oklch chart, converted to sRGB and
clipped), so no sector is brighter than another by accident; the Koeppen groups A-E carry one fixed categorical set with a texture-free
marker (their identity is also written as a letter wherever they appear). Chart-grade [approx] throughout: every figure is a
rendering of banked frame data and census counts."""
import os, json
import numpy as np
import matplotlib
matplotlib.use('Agg'); import matplotlib.pyplot as plt
TW = 452.97 / 72.27          # the manuscript's text width in inches (11pt article, 1in margins); figures are drawn at this width and included unscaled
FS = 8                       # the type of every label: 8pt DejaVu Sans, which sits visibly below the 11pt Computer Modern text (its x-height is larger); annotations at FS-1
plt.rcParams.update({'font.size': FS, 'axes.titlesize': FS, 'axes.labelsize': FS, 'xtick.labelsize': FS - 1, 'ytick.labelsize': FS - 1, 'legend.fontsize': FS - 1,
                     'font.family': 'sans-serif', 'pdf.fonttype': 42, 'axes.edgecolor': '#999999', 'axes.linewidth': 0.6})

HERE = os.path.dirname(os.path.abspath(__file__))
VAL = os.path.abspath(os.path.join(HERE, '..'))                      # validation/
OUT = os.path.abspath(os.path.join(VAL, '..', 'figures'))            # the manuscript's figures/
import sys as _sys; _sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from design import B2, B3   # D37-a: ten sectors
NAMES = {10: 'tree', 20: 'shrub', 30: 'grass', 40: 'crop', 50: 'built', 60: 'bare', 70: 'snow', 80: 'water', 90: 'wetland', 100: 'moss'}
ORDER = [10, 20, 30, 40, 50, 60, 70, 80, 90, 100]
SYMBOL = {10: '^', 20: 'v', 30: 's', 40: 'D', 50: 'P', 60: 'o', 70: '*', 80: 'h', 90: 'p', 100: 'X'}       # the class base symbols
KOPPEN = {'A': '#2a9d8f', 'B': '#e9a23b', 'C': '#6aa84f', 'D': '#4d7cc1', 'E': '#9c8fb5'}                  # tropical, arid, temperate, cold, polar
KOPPEN_NAME = {'A': 'tropical', 'B': 'arid', 'C': 'temperate', 'D': 'cold', 'E': 'polar'}
GROUP = {**{k: 'A' for k in range(1, 4)}, **{k: 'B' for k in range(4, 8)}, **{k: 'C' for k in range(8, 17)}, **{k: 'D' for k in range(17, 29)}, **{k: 'E' for k in range(29, 31)}}
LAND = '#d9d9d9'; INK = '#222222'; GRID = '#cfcfcf'

def oklch_to_srgb(L, C, h_deg):
    """Oklch -> sRGB (clipped), Bjorn Ottosson's matrices."""
    h = np.radians(h_deg); a = C * np.cos(h); b = C * np.sin(h)
    l_ = L + 0.3963377774 * a + 0.2158037573 * b; m_ = L - 0.1055613458 * a - 0.0638541728 * b; s_ = L - 0.0894841775 * a - 1.2914855480 * b
    l, m, s = l_**3, m_**3, s_**3
    r = 4.0767416621 * l - 3.3077115913 * m + 0.2309699292 * s; g = -1.2684380046 * l + 2.6097574011 * m - 0.3413193965 * s; bb = -0.0041960863 * l - 0.7034186147 * m + 1.7076147010 * s
    def gam(x): x = np.clip(x, 0, 1); return np.where(x <= 0.0031308, 12.92 * x, 1.055 * np.power(x, 1/2.4) - 0.055)
    return np.stack([gam(r), gam(g), gam(bb)], -1)

def sector_hue(k, arc, L=0.72, C=0.14, sat=1.0):
    """the colour of sector k (0..B2-1): a circle spans the full wheel, an arc an open range of 300 degrees from the origin; the
    saturation (chroma) carries the next digit."""
    span = 360.0 if not arc else 300.0
    return oklch_to_srgb(L, C * sat, 20 + span * (k + 0.5) / B2)

def sector_colours(arc, sat=1.0): return np.array([sector_hue(k, arc, sat=sat) for k in range(B2)])

def load_frames():
    f = np.load(os.path.join(VAL, 'sector_frames_global.npz'))
    return {c: dict(mu=f[f'mu_{c}'], comp=f[f'comp_{c}'], meta=f[f'meta_{c}'], ring=bool(f[f'meta_{c}'][0]), arc=bool(f[f'meta_{c}'][1]), origin=float(f[f'meta_{c}'][2])) for c in ORDER if f'mu_{c}' in f.files}

def load_register():
    """the labelled census nodes of record with their digits: lon, lat, y (class), s2, s3, t, and the census source."""
    N = np.load(os.path.join(VAL, 'nodes_global.npz')); R = np.load(os.path.join(VAL, 't16_global', 'register_global.npz'))
    key = lambda lon, lat: np.round(lon, 6) * 1000 + np.round(lat, 6) / 1000
    rk = key(R['lon'], R['lat']); o = np.argsort(rk); p = np.searchsorted(rk[o], key(N['lon'], N['lat'])); ix = o[np.clip(p, 0, len(o)-1)]
    ok = (R['lon'][ix] == N['lon']) & (R['lat'][ix] == N['lat'])
    d = R['digits'][ix]
    return dict(lon=N['lon'][ok], lat=N['lat'][ok], y=N['y'][ok], s2=d[ok, 1], s3=d[ok, 2], t=d[ok, 3], src=N['src'][ok], X=N['X'][ok])

def phase(fr, X):
    Z = (X - fr['mu']) @ fr['comp'].T; return (np.arctan2(Z[:, 1], Z[:, 0]) - fr['origin']) % (2 * np.pi)

def savefig(fig, name):
    os.makedirs(OUT, exist_ok=True); path = os.path.join(OUT, name); fig.savefig(path, bbox_inches='tight'); print('written', path)
