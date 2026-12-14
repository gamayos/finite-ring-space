#!/usr/bin/env python3
"""colour_schemes.py -- the visualisation schemas of the 41-landuse register (13 December 2026; reports/colour-study-20261213.md).
A schema maps the class H B L1 L2 L3 of a node to a 24-bit colour hsv(#abcdef), the hue, saturation and value bytes, and from there
to sRGB. The schemas are kept apart from the encoding: register.py knows no colour, a schema reads the word and the tables of
colour_wheels.json (built by colour_wheels.py from the record and the WorldCover majorities), and an application may deploy a
schema of its own by the same interface. Three schemas are recorded, WA2b the default.

Common to all three:
  the class fields from the word (register.prefix_of): H = bit 0, B = bits 1-3, L1 = bits 4-7, L2 = bits 8-11, L3 = bits 12-15;
  the content ranks r1, r2, r3 of the digits (a ring keeps its digit order; a codebook's codewords are ranked by their angle on the
  prefix's own plane, tables['ranks']);
  the value byte (decision D55-a): d = circular distance of B from the hemisphere's equator-most sector b_eq (tables['value']),
  side = 1 when B lies on the half of the ring after b_eq, V = 255 - 24 d - 8 (1 - H') - 4 (1 - side), H' = 1 for the north.
Q1   the byte scheme of the author: hue byte = 16 r1 + r3; saturation byte = 128 + 8 r2 (the upper half); label-free.
WA1  the anchored bands: hue byte = 16 band[r1] + r3 with the sector's band table; saturation byte 128 + 20 (r2 + 0.5)/16 for a grey
     (snow) cell, 158 + 97 (r2 + 0.5)/16 otherwise.
WA2b the anchored disc (the default): hue byte and saturation byte of the (r1, r2) cell from the sector's table; L3 a shade of one
     hue-byte step: hue12 = 16 hue_byte + r3 on a 4096-step wheel.
Usage as a module:  from colour_schemes import render; rgb = render(words, tables, scheme='WA2b')
Usage as a script:  python3 colour_schemes.py <register_nodes.npz> <colour_wheels.json> [scheme] -- prints the anchor shares of the
scheme on the census (the check against the study)."""
import sys, json, numpy as np
from register import prefix_of, B1, B, HEMI

SCHEMES = ('Q1', 'WA1', 'WA2b'); DEFAULT = 'WA2b'

def load_tables(path): return json.load(open(path))

def class_fields(words):
    c = prefix_of(np.asarray(words, dtype=np.uint64), 4).astype(np.int64)
    return (c >> 15) & 1, (c >> 12) & 7, (c >> 8) & 15, (c >> 4) & 15, c & 15

def content_ranks(H, Bd, L1, L2, L3, tables):
    """the content ranks of the three digits from tables['ranks'] (identity where a prefix is absent from the table)."""
    rk = tables['ranks']; r = []
    for name, digit, prefix in (('L1', L1, H * 16 + Bd), ('L2', L2, (H * 16 + Bd) * 16 + L1), ('L3', L3, ((H * 16 + Bd) * 16 + L1) * 16 + L2)):
        perm = rk.get(name, {}); out = np.array(digit, dtype=np.int64).copy()
        for p in np.unique(prefix):
            key = str(int(p))
            if key in perm: m = prefix == p; out[m] = np.asarray(perm[key])[digit[m]]
        r.append(out)
    return r

def value_byte(H, Bd, tables):
    beq = np.array([tables['value'][HEMI[h]]['b_eq'] for h in H]); diff = (Bd - beq) % 8; d = np.minimum(diff, 8 - diff); side = (diff <= 4).astype(int)
    return 255 - 24 * d - 8 * H - 4 * (1 - side)      # H = 0 north, 1 south

def bytes_q1(H, Bd, r1, r2, r3, tables): return 16 * r1 + r3, 128 + 8 * r2, value_byte(H, Bd, tables)

def bytes_wa1(H, Bd, r1, r2, r3, tables):
    hb = np.zeros(len(H), int); sb = np.zeros(len(H), int)
    for h in (0, 1):
        for b in range(B1):
            m = (H == h) & (Bd == b)
            if not m.any(): continue
            t = tables['WA1'][f'{HEMI[h]}{b}']; band = np.asarray(t['band'])[r1[m]]; grey = np.asarray(t['grey'])[r1[m]]
            hb[m] = 16 * band + r3[m]; sb[m] = np.where(grey, 128 + np.round(20 * (r2[m] + 0.5) / 16), 158 + np.round(97 * (r2[m] + 0.5) / 16)).astype(int)
    return hb, sb, value_byte(H, Bd, tables)

def bytes_wa2b(H, Bd, r1, r2, r3, tables):
    """returns the 12-bit hue (16 hue_byte + r3), the saturation byte and the value byte."""
    h12 = np.zeros(len(H), int); sb = np.zeros(len(H), int)
    for h in (0, 1):
        for b in range(B1):
            m = (H == h) & (Bd == b)
            if not m.any(): continue
            t = tables['WA2b'][f'{HEMI[h]}{b}']; lut_h = np.full((B, B), -1); lut_s = np.full((B, B), -1)
            for a1, a2, hb_, sb_, *_ in t['cells']: lut_h[a1, a2] = hb_; lut_s[a1, a2] = sb_
            hh = lut_h[r1[m], r2[m]]; ss = lut_s[r1[m], r2[m]]
            miss = hh < 0   # a cell absent from the table (no labelled node): the free range at a neutral place
            hh = np.where(miss, int(0.8 * 256) % 256, hh); ss = np.where(miss, 158, ss)
            h12[m] = 16 * hh + r3[m]; sb[m] = ss
    return h12, sb, value_byte(H, Bd, tables)

def hsv_to_rgb(h, s, v):
    """h, s, v in [0, 1): the sRGB triple (the HSV of the hexcone, as in the hsv(#abcdef) notation)."""
    h = np.asarray(h, float) % 1.0; s = np.asarray(s, float); v = np.asarray(v, float)
    i = np.floor(h * 6).astype(int) % 6; f = h * 6 - np.floor(h * 6); p = v * (1 - s); q = v * (1 - s * f); t = v * (1 - s * (1 - f))
    r = np.choose(i, [v, q, p, p, t, v]); g = np.choose(i, [t, v, v, q, p, p]); b = np.choose(i, [p, p, t, v, v, q])
    return np.stack([r, g, b], -1)

def render(words, tables, scheme=DEFAULT):
    """the sRGB colour of every word under the scheme, with the colour bytes."""
    H, Bd, L1, L2, L3 = class_fields(words); r1, r2, r3 = content_ranks(H, Bd, L1, L2, L3, tables)
    if scheme == 'Q1': hb, sb, vb = bytes_q1(H, Bd, r1, r2, r3, tables); hue = hb / 256.0
    elif scheme == 'WA1': hb, sb, vb = bytes_wa1(H, Bd, r1, r2, r3, tables); hue = hb / 256.0
    elif scheme == 'WA2b': h12, sb, vb = bytes_wa2b(H, Bd, r1, r2, r3, tables); hue = h12 / 4096.0; hb = h12 // 16
    else: raise ValueError(scheme)
    return hsv_to_rgb(hue, sb / 255.0, vb / 255.0), dict(hue_byte=hb, sat_byte=sb, val_byte=vb, hue=hue)

if __name__ == '__main__':
    reg_path, tab_path = sys.argv[1:3]; scheme = sys.argv[3] if len(sys.argv) > 3 else DEFAULT
    Rg = np.load(reg_path); tables = load_tables(tab_path); rgb, by = render(Rg['word'], tables, scheme)
    y = np.where(Rg['y'] == 95, 90, Rg['y']).astype(int); hue = by['hue'] * 360; sat = by['sat_byte'] / 255.0
    for cls, (h0, h1) in ((10, (95, 150)), (80, (195, 235)), (50, (345, 375)), (60, (40, 60))):
        inr = ((hue - h0) % 360 <= (h1 - h0)) & (sat >= 0.6); print(f'{scheme}: class {cls} in its region {inr[y == cls].mean():.3f}, others {inr[y != cls].mean():.3f}')
    grey = sat < 0.6; print(f'{scheme}: snow grey {grey[y == 70].mean():.3f}, others {grey[y != 70].mean():.3f}; value range {by["val_byte"].min()}-{by["val_byte"].max()}')
