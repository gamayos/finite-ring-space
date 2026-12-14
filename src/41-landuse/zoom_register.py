#!/usr/bin/env python3
"""zoom_register.py -- the register at 10 m on the validation window of Figure 3 (D59-a, 13 December 2026): every pixel's embedding
of zoom_kornik.npz encoded with the frames of record (register.encode), rendered under the schemas Q1 and WA2b (colour_schemes.py),
and read against WorldCover 2021 at the pixel: the share of each anchored class's pixels rendered inside its region and the share of
the other pixels in it, the classes and prefixes present, the biome digits. Writes <outdir>/zoom_kornik_register.npz (word, hemi,
digits, rgb_wa2b, rgb_q1 as 256 x 256 images) and zoom_kornik_register.json. Chart-grade [approx]; the counts exact.
Usage: python3 zoom_register.py <zoom_kornik.npz> <register_frames stem> <colour_wheels.json> <outdir>"""
import sys, os, json, time, numpy as np
from register import load_model, encode, unit, class_str, prefix_of
from colour_schemes import render, load_tables

REGIONS = {'tree': (95, 150, 10), 'water': (195, 235, 80), 'built': (345, 375, 50), 'bare': (40, 60, 60)}

def main():
    zpath, stem, tpath, outdir = sys.argv[1:5]; os.makedirs(outdir, exist_ok=True)
    d = np.load(zpath); n = int(d['size']); X = unit(d['X'].reshape(-1, 64).astype(np.float32)); model = load_model(stem); T = load_tables(tpath)
    t = time.time(); h, dg, w = encode(model, X); print(f'encoded {len(w)} pixels in {time.time() - t:.0f} s')
    out = dict(centre=d['centre'].tolist(), size=n, pixels=int(len(w)), hemisphere_north=float((h == 0).mean()), anchors={}, schemes={})
    cls = prefix_of(w, 4); u, c = np.unique(cls, return_counts=True); out['classes'] = int(len(u)); out['largest_classes'] = [(class_str(int(k)), int(m)) for k, m in sorted(zip(u, c), key=lambda x: -x[1])[:8]]
    out['depth2_prefixes'] = int(len(np.unique(prefix_of(w, 2)))); out['biome_digits'] = {int(k): int(m) for k, m in zip(*np.unique(dg[:, 0], return_counts=True))}
    wc = d['wc'].reshape(-1); out['worldcover_pixels'] = {int(k): int(m) for k, m in zip(*np.unique(wc, return_counts=True))}
    res = {}
    for scheme in ('WA2b', 'Q1'):
        rgb, by = render(w, T, scheme); res[scheme] = (rgb * 255).astype(np.uint8).reshape(n, n, 3)
        hue = by['hue'] * 360; sat = by['sat_byte'] / 255; a = {}
        for nm, (h0, h1, k) in REGIONS.items():
            inr = ((hue - h0) % 360 <= (h1 - h0)) & (sat >= 0.6); a[nm] = dict(pixels=int((wc == k).sum()), in_region=round(float(inr[wc == k].mean()), 3) if (wc == k).any() else None, others_in_region=round(float(inr[wc != k].mean()), 3))
        a['grey'] = dict(share=round(float((sat < 0.6).mean()), 3)); out['anchors'][scheme] = a
        print(f'{scheme}: ' + '; '.join(f"{nm} {v.get('in_region')} / {v.get('others_in_region')}" for nm, v in a.items() if nm != 'grey') + f"; grey {a['grey']['share']}")
    print('classes', out['classes'], '; depth-2 prefixes', out['depth2_prefixes'], '; biome digits', out['biome_digits'])
    np.savez_compressed(os.path.join(outdir, 'zoom_kornik_register.npz'), word=w, hemi=h, digits=dg, rgb_wa2b=res['WA2b'], rgb_q1=res['Q1'])
    json.dump(out, open(os.path.join(outdir, 'zoom_kornik_register.json'), 'w'), indent=1); print('written', os.path.join(outdir, 'zoom_kornik_register.npz'))

if __name__ == '__main__': main()
