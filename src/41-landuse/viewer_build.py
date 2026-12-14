#!/usr/bin/env python3
"""viewer_build.py -- 41-landuse T32: the interactive viewer (13 December 2026). Writes viewer/index.html, one self-contained page:
the word of every labelled census node as a raster on the 0.2 degree grid, the colour of every one of the 65,536 classes under each
of the three schemas of record (Q1, WA1, WA2b; colour_schemes.render on the class alone, checked against the words), the 10 m window
at Kornik (its words, its WorldCover labels, its Sentinel-2 true colour), and the legend of the anchors (t37_global/colour_wheels.json).
The page carries no embedding and no basemap tile; its data are zlib-compressed and base64-encoded in the HTML, decoded in the browser.
framed-rational status: [APPROX] (a rendering; the words are the record's, the colours the schemas').
Inputs: register_nodes.npz, t37_global/colour_wheels.json, t37_global/zoom_kornik_register.npz, zoom_kornik.npz, viewer_template.html.
Usage: python3 viewer_build.py [--out viewer/index.html]"""
import sys, os, json, zlib, base64, hashlib, numpy as np
from register import class_str
from colour_schemes import render, load_tables, SCHEMES

HERE = os.path.dirname(os.path.abspath(__file__))
STEP = 0.2; LON0 = -179.9; LAT0 = -59.5; COLS = 1800; ROWS = 698
WC = {10: ('tree cover', '#006400'), 20: ('shrubland', '#ffbb22'), 30: ('grassland', '#ffff4c'), 40: ('cropland', '#f096ff'), 50: ('built-up', '#fa0000'),
      60: ('bare, sparse vegetation', '#b4b4b4'), 70: ('snow and ice', '#f0f0f0'), 80: ('permanent water', '#0064c8'), 90: ('herbaceous wetland', '#0096a0'),
      95: ('mangroves', '#00cf75'), 100: ('moss and lichen', '#fae6a0')}
ANCHOR_CLASSES = {'tree': 10, 'water': 80, 'built': 50, 'bare': 60, 'snow': 70}

def b64z(b): return base64.b64encode(zlib.compress(bytes(b), 9)).decode('ascii')

def anchor_shares(words, y, tables, scheme):
    """the anchor shares of the scheme on the census, each anchor in the scheme's own region (the check of colour_schemes.py and E21), as a sentence."""
    rgb, by = render(words, tables, scheme); sat = by['sat_byte'] / 255.0; out = []
    if scheme == 'WA2b':
        hue = by['hue'] * 360
        for name, (h0, h1, s0, s1) in tables['anchors']['WA2b']['regions'].items():
            if name == 'snow': continue
            inr = ((hue - h0) % 360 <= (h1 - h0)) & (sat >= s0); out.append(f'{inr[y == ANCHOR_CLASSES[name]].mean():.2f} of {name} nodes in its region')
        grey = sat < 0.6; out.append(f'{grey[y == 70].mean():.2f} of snow nodes grey')
    elif scheme == 'WA1':
        band = by['hue_byte'] >> 4
        for name in ('tree', 'water', 'built'):
            inb = np.isin(band, tables['anchors']['WA1'][name]) & (sat >= 0.6); out.append(f'{inb[y == ANCHOR_CLASSES[name]].mean():.2f} of {name} nodes in its bands')
        grey = sat < 0.6; out.append(f'{grey[y == 70].mean():.2f} of snow nodes grey')
    else:
        return 'no anchor: the hue is the content rank, label-free'
    return ', '.join(out)

def main():
    out = sys.argv[sys.argv.index('--out') + 1] if '--out' in sys.argv else os.path.join(HERE, 'viewer', 'index.html')
    Rg = np.load(os.path.join(HERE, 'register_nodes.npz')); tables = load_tables(os.path.join(HERE, 't37_global', 'colour_wheels.json'))
    words, y = Rg['word'].astype(np.uint32), Rg['y'].astype(np.int64)
    col = np.round((Rg['lon'] - LON0) / STEP).astype(int); row = np.round((Rg['lat'] - LAT0) / STEP).astype(int)
    assert col.min() >= 0 and col.max() < COLS and row.min() >= 0 and row.max() < ROWS, 'a node off the grid'
    idx = row * COLS + col; assert len(np.unique(idx)) == len(idx), 'two nodes in one cell'
    raster_w = np.zeros(ROWS * COLS, np.uint32); raster_w[idx] = words; raster_y = np.zeros(ROWS * COLS, np.uint8); raster_y[idx] = y
    # the colour of every class under every scheme, from the class alone; checked against the colours of the words
    classes = (np.arange(65536, dtype=np.uint32) << np.uint32(16)); lut = np.zeros((len(SCHEMES), 65536, 3), np.uint8); shares = {}
    for k, s in enumerate(SCHEMES):
        rgb_c, _ = render(classes, tables, s); lut[k] = (rgb_c * 255).astype(np.uint8)   # the quantisation of zoom_register.py
        rgb_w, _ = render(words, tables, s); assert np.array_equal(lut[k][words >> np.uint32(16)], (rgb_w * 255).astype(np.uint8)), f'{s}: a colour depends on more than the class'
        shares[s] = anchor_shares(words, y, tables, s); print(f'{s}: {shares[s]}')
    # the 10 m window
    Z = np.load(os.path.join(HERE, 't37_global', 'zoom_kornik_register.npz')); K = np.load(os.path.join(HERE, 'zoom_kornik.npz'))
    wword = Z['word'].astype(np.uint32); assert wword.shape == (65536,)
    rgb_z, _ = render(wword, tables, 'WA2b'); assert np.array_equal((rgb_z * 255).astype(np.uint8).reshape(256, 256, 3), Z['rgb_wa2b']), 'the window words are not in raster order'
    wwc = K['wc'].astype(np.uint8).reshape(-1); s2 = np.clip((K['s2'] - 0.01) / 0.19, 0, 1) ** (1 / 1.5); ws2 = np.round(s2 * 255).astype(np.uint8).reshape(-1, 3)
    clat, clon = float(K['centre'][0]), float(K['centre'][1])   # the window's centre is stored (lat, lon)
    wcol = int(round((clon - LON0) / STEP)); wrow = int(round((clat - LAT0) / STEP))
    meta = dict(rows=ROWS, cols=COLS, lon0=LON0, lat0=LAT0, step=STEP, n=int(len(words)), classes=int(len(np.unique(words >> np.uint32(16)))),
                schemes=list(SCHEMES), default_scheme='WA2b', anchors=tables['anchors'], value=tables['value'], shares=shares,
                wc={str(k): list(v) for k, v in WC.items()},
                window=dict(centre=[clat, clon], size=int(K['size']), pixel_deg=[float(K['pixel_deg'][0]), float(K['pixel_deg'][1])],
                            north=float(K['north']), west=float(K['west']), col=wcol, row=wrow, classes=int(len(np.unique(wword >> np.uint32(16))))),
                foot=('The register: one 32-bit word per node, the first four hexadecimal digits the class (the hemisphere, the biome and three levels), computed by '
                      'one rule from the AlphaEarth Foundations annual embedding (Google DeepMind, 2025) with the frames of record of 41-landuse; the embeddings '
                      'themselves are not carried by this page. The three schemas are visualisations kept apart from the encoding (Definition 7.1 of the paper); '
                      'an application may deploy its own by the same interface (validation/colour_schemes.py). WorldCover 2021 © ESA WorldCover project 2021, '
                      'contains modified Copernicus Sentinel data (2021) processed by the ESA WorldCover consortium, CC BY 4.0. The window: contains modified '
                      'Copernicus Sentinel-2 data (2023). Built by validation/viewer_build.py from the banked record.'))
    census_b = raster_w.astype('<u4').tobytes() + raster_y.tobytes()
    win_b = wword.astype('<u4').tobytes() + wwc.tobytes() + ws2.tobytes()
    tpl = open(os.path.join(HERE, 'viewer_template.html'), encoding='utf-8').read()
    html = (tpl.replace('__META__', json.dumps(meta, separators=(',', ':'))).replace('__CENSUS_B64__', b64z(census_b))
               .replace('__LUT_B64__', b64z(lut.tobytes())).replace('__WINDOW_B64__', b64z(win_b)))
    os.makedirs(os.path.dirname(out), exist_ok=True); open(out, 'w', encoding='utf-8').write(html)
    print(f'written {out}: {len(html):,} bytes (census {len(b64z(census_b)):,}, lut {len(b64z(lut.tobytes())):,}, window {len(b64z(win_b)):,} base64); md5 {hashlib.md5(html.encode()).hexdigest()}')

if __name__ == '__main__': main()
