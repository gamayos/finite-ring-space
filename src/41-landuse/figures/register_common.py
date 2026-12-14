"""register_common.py -- the loaders of the register of record and the diagram palette of the ring figures (T27; T37 stage H, 13 December
2026). The colour of a node on a map is not here: it is the visualisation schema of colour_schemes.py on the tables of
colour_wheels.json (Definition 7.1 of the manuscript, ledger B6; the default WA2b), kept apart from the encoding and from the figures.
The ring diagrams (the biome wheels, the second-level wheels, the sector against latitude) picture the frames, not the word: their
sectors take the diagram palette below, one hue per sector round the wheel in the Oklch chart, the southern wheel a step darker, and
their reference rings (Koeppen groups, RESOLVE biomes) a muted palette of their own, so that no colour of a diagram reads as a colour
of the map. Every figure is drawn at the manuscript's text width with its type at 8pt and included unscaled. Chart-grade [approx]:
every figure renders banked frame data and census counts."""
import os, sys, json
import numpy as np
from atlas_common import TW, FS, plt, oklch_to_srgb, KOPPEN, KOPPEN_NAME, GROUP, LAND, INK, GRID, VAL, OUT, savefig, NAMES, SYMBOL
sys.path.insert(0, VAL)
from register import load_model, encode, prefix_of, unit, B1, B, HEMI
from colour_schemes import render as render_schema, load_tables, DEFAULT as DEFAULT_SCHEME

DIAGRAM_L = {0: 0.74, 1: 0.62}                       # the lightness of the diagram wheels (north, south)
BIOME_NAME = {1: 'tropical moist forest', 2: 'tropical dry forest', 3: 'tropical conifer forest', 4: 'temperate broadleaf forest', 5: 'temperate conifer forest',
              6: 'boreal forest', 7: 'tropical savanna', 8: 'temperate grassland', 9: 'flooded grassland', 10: 'montane grassland', 11: 'tundra',
              12: 'mediterranean', 13: 'desert and xeric shrubland', 14: 'mangrove'}
# the muted reference palettes of the diagrams: the Koeppen groups in five lightness steps of one neutral hue, the RESOLVE biomes in
# their conventional hue families at low chroma (atlas_common.KOPPEN stays the palette of the earlier design's figures)
KOPPEN_MUTED = {g: oklch_to_srgb(L, 0.025, 250) for g, L in zip('ABCDE', (0.86, 0.76, 0.66, 0.56, 0.46))}
BIOME_COL = {1: '#4a7a5a', 2: '#8aa07a', 3: '#6d8c6a', 4: '#7d9a7b', 5: '#587a5f', 6: '#3f5f49', 7: '#b8a46e', 8: '#c9bb8e', 9: '#8fb3ab', 10: '#a9bfa4',
             11: '#a9b8c4', 12: '#9a7a5c', 13: '#c7a37a', 14: '#6e9a94'}

def wheel_colour(h, k, nsec, L=None, C=0.14):
    """the diagram palette: sector k of a wheel of nsec sectors in the hemisphere h, one hue per sector round the Oklch wheel."""
    return oklch_to_srgb(DIAGRAM_L[int(h)] if L is None else L, C, 20 + 360.0 * (k + 0.5) / nsec)
def wheel_colours(h, nsec): return np.array([wheel_colour(h, k, nsec) for k in range(nsec)])

def level2_kind(model, h, b):
    fr = model['frames'].get((2, int(h) * 16 + int(b)))
    if fr is None: return 'codebook'
    return ('arc' if fr['arc'] else 'circle') if fr['ring'] else 'codebook'

def load_record():
    """the labelled census nodes of record: lon, lat, y, hemi, digits, word, X; the external layers at the nodes (koppen, biome); the model."""
    R = np.load(os.path.join(VAL, 'register_nodes.npz')); N = np.load(os.path.join(VAL, 'nodes_global.npz'))
    assert np.array_equal(R['lon'], N['lon']) and np.array_equal(R['lat'], N['lat'])
    def nidx(lon, lat): return np.round((lon - 0.1) / 0.2).astype(np.int64) * 100000 + np.round((lat - 0.1) / 0.2).astype(np.int64)
    E = np.load(os.path.join(VAL, 'external_table.npz')); pos = {int(v): i for i, v in enumerate(nidx(E['lon'], E['lat']))}
    ie = np.array([pos.get(int(v), -1) for v in nidx(R['lon'], R['lat'])]); has = ie >= 0
    kop = np.full(len(ie), -1); kop[has] = E['koppen'][ie[has]]
    Rb = np.load(os.path.join(VAL, 'external_resolve.npz')); bio = np.full(len(ie), -1); bio[has] = Rb['biome'][ie[has]]
    model = load_model(os.path.join(VAL, 'register_frames'))
    return dict(lon=R['lon'], lat=R['lat'], y=R['y'], hemi=R['hemi'].astype(int), digits=R['digits'].astype(int), word=R['word'], X=unit(N['X'].astype(np.float32)),
                koppen=kop, biome=bio, land_lon=E['lon'], land_lat=E['lat'], model=model)

def map_colours(words, scheme=DEFAULT_SCHEME):
    """the colour of every word on a map under the named schema (the tables of t37_global/colour_wheels.json)."""
    tables = load_tables(os.path.join(VAL, 't37_global', 'colour_wheels.json')); rgb, by = render_schema(words, tables, scheme); return rgb, by, tables

def continent(lon, lat):
    from class_frames import continent as cf
    return cf(lon, lat)
