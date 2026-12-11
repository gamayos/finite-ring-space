"""census_export.py -- T07 of the 41-landuse blueprint (decision D1-a of 1 December 2026: resume with T07 first): the global census.
The frame F1 of the validation protocol: the 0.2-degree global grid, one 10 m pixel per node, the AlphaEarth annual embedding
(64 bands A00-A63) exported per box as an Earth Engine FeatureCollection asset, and the WorldCover 2021 v200 label (band Map) at the
same nodes as a separate label table per box (the two are merged by node by census_read_global.py). Seventeen boxes (2023) are banked (validation/census_02_part*.npz; labels fetched post hoc, deviation
D-2): the first seventeen of the forty-eight in column-major order, the columns 180W to 90W complete and the box (60W, 60S); the
three boxes of the 60W column north of 25S are not banked (checked against the banked nodes, 1 December 2026: zero nodes there).
This script exports the remaining thirty-one boxes for 2023 and the same nodes for 2022 and 2024 (T15, T26), and a label-only
table for every box so that D-2 is closed on the global census.

The grid and the boxes are fixed here, so that every run names the same nodes: boxes of 30 degrees of longitude from -180 and
35 degrees of latitude from -60 (12 x 4 = 48); nodes at (lon0 + 0.2 i + 0.1, lat0 + 0.2 j + 0.1) inside the box; land nodes
are those with a WorldCover label (the ocean has none). Assets are named by geometry, ring_census_02_<W|E><lon0><S|N><lat0>_<year>
(W060S25 is the box with its south-west corner at 60W, 25S; Earth Engine names admit no '+'; the one task started before this rule,
W-060_S-25_2023 of 1 December 2026, keeps its name and is recognised by the reader and by this script),
so that a box is never exported twice under two names; the banked assets keep their names (box00-box16; the same grid, the
same column-major order) and the reader merges by coordinates.

Usage:
  python3 census_export.py --key <service-account.json> --list            # the boxes, their asset state, the task count; no task started
  python3 census_export.py --key <service-account.json> --start 2023      # start the 2023 exports of the boxes that have no asset
  python3 census_export.py --key <service-account.json> --start 2022 2024 # the other years, on the same nodes
  python3 census_export.py --key <service-account.json> --labels          # the label-only tables for every box (closes D-2)
Decision D6 of the blueprint (the compute tier or the schedule) is the author's: --start consumes the project's quota.
  python3 census_export.py --key <service-account.json> --cancel-ready    # cancel every READY task (to resubmit under a changed definition)
  python3 census_export.py --key <service-account.json> --cancel-running  # cancel the RUNNING tasks as well (their boxes are resubmitted by the next --start)
A FAILED task's box has no asset and no pending task, so the next --start resubmits it.
The reader is census_read.py, extended to the new names (census_read_global.py, T07). Chart-grade [approx]."""
import argparse, json, sys, time

LON0 = list(range(-180, 180, 30)); LAT0 = list(range(-60, 80, 35))            # 12 x 4 boxes
BOXES = [(x, y) for x in LON0 for y in LAT0]
EMBED = 'GOOGLE/SATELLITE_EMBEDDING/V1/ANNUAL'; WC = 'ESA/WorldCover/v200'
PROJECT = 'agh-ml-2025'; PREFIX = f'projects/{PROJECT}/assets/ring_census_02'
BANDS = [f'A{i:02d}' for i in range(64)]
TILESCALE = 16     # 1 December 2026, 18:40: the first box (60W, 25S) failed out of memory at the default; the mosaic is also bounded to the box
# 1 December 2026, 20:40: the whole box failed out of memory at tileScale 16 as well (five attempts), as did a box that is almost all ocean,
# so the point count is not the driver. The difference from the September exports, which completed whole boxes, is the WorldCover band
# added to the embedding image: a 10 m EPSG:4326 band beside UTM bands is reprojected at every tile. The embedding tables are therefore
# exported without the label band (as in September; the ocean is dropped by the embedding's own mask) and the label comes from the
# label tables (wc alone, one projection), which the reader merges by node. Quadrants (--quadrants) halve each side as a further margin.

def geom(x, y): return f"{'W' if x < 0 else 'E'}{abs(x):03d}{'S' if y < 0 else 'N'}{abs(y):02d}"
def name(x, y, year, labels=False):
    return f"ring_census_02_{geom(x, y)}_{'labels' if labels else year}"
LEGACY = {'ring_census_02_W060S25_2023': 'ring_census_02_W-060_S-25_2023'}     # started 1 December 2026 under the first naming
QUADS = ((0, 0), (1, 0), (0, 1), (1, 1))     # --quadrants: a box in four parts, 75 x 88 (or 87) nodes each, assets <geom>q<k>_<year>
def qname(x, y, k, year): return f"ring_census_02_{geom(x, y)}q{k}_{'labels' if year is None else year}"
def has(n, existing, x=None, y=None, year=None):
    if n in existing or LEGACY.get(n) in existing: return True
    return year is not None and all(qname(x, y, k, year) in existing for k in range(4))

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--key', required=True); ap.add_argument('--list', action='store_true')
    ap.add_argument('--start', nargs='*', type=int, default=None); ap.add_argument('--labels', action='store_true')
    ap.add_argument('--banked', action='store_true', help='also export the 17 banked boxes for 2023 under the new names (default: skip them)')
    ap.add_argument('--cancel-ready', action='store_true', help='cancel every READY (queued, not started) task of this project and exit')
    ap.add_argument('--quadrants', action='store_true', help='export each remaining box as four quadrant tasks (for a box that fails out of memory whole)')
    ap.add_argument('--cancel-running', action='store_true', help='cancel every RUNNING task and exit')
    ap.add_argument('--box', default=None, help='restrict --start/--labels to one box, by its geometry name (W060S25)')
    a = ap.parse_args()
    import ee
    key = json.load(open(a.key)); ee.Initialize(ee.ServiceAccountCredentials(key['client_email'], a.key), project=PROJECT)
    if a.cancel_ready or a.cancel_running:
        states = ({'READY'} if a.cancel_ready else set()) | ({'RUNNING'} if a.cancel_running else set()); n = 0
        for t in ee.data.getTaskList():
            if t['state'] in states: ee.data.cancelTask(t['id']); n += 1
        print(f'{n} task(s) cancelled ({", ".join(sorted(states))})'); return
    existing = {asset['id'].split('/')[-1] for asset in ee.data.listAssets({'parent': f'projects/{PROJECT}/assets'}).get('assets', [])}
    tasks = ee.data.getTaskList()
    pending = {t['description'] for t in tasks if t['state'] in ('READY', 'RUNNING')}   # queued or running: not started twice
    empty = {t['description'] for t in tasks if t['state'] == 'FAILED' and 'Table is empty' in t.get('error_message', '')}   # an all-ocean part: done, no asset
    existing |= pending | empty
    banked = set(BOXES[:17])        # box00-box16 of September 2026, column-major from (-180, -60): four columns and (-60, -60)
    wc = ee.Image(f'{WC}/2021').select('Map')
    def nodes(x, y, q=None):
        i0, i1, j0, j1 = (0, 149, 0, 174) if q is None else ((0, 74) if q[0] == 0 else (75, 149)) + ((0, 87) if q[1] == 0 else (88, 174))
        lons = ee.List.sequence(i0, i1).map(lambda i: ee.Number(i).multiply(0.2).add(x + 0.1))     # 150 x 175 = 26,250 nodes per box
        lats = ee.List.sequence(j0, j1).map(lambda i: ee.Number(i).multiply(0.2).add(y + 0.1))
        pts = lons.map(lambda lo: lats.map(lambda la: ee.Feature(ee.Geometry.Point([lo, la])))).flatten()
        return ee.FeatureCollection(pts)
    def embedding(year, x, y):
        box = ee.Geometry.Rectangle([x, y, x + 30, y + 35], 'EPSG:4326', False)
        return ee.ImageCollection(EMBED).filterDate(f'{year}-01-01', f'{year + 1}-01-01').filterBounds(box).mosaic().select(BANDS)
    started = []
    for (x, y) in BOXES:
        tags = []
        for year in (2022, 2023, 2024):
            tags.append(f"{year}:{'asset' if has(name(x, y, year), existing, x, y, year) else '-'}")
        tags.append(f"labels:{'asset' if has(name(x, y, None, True), existing, x, y, None) or all(qname(x, y, k, None) in existing for k in range(4)) else '-'}")
        print(f"box W{x:+04d} S{y:+03d}  {'(2023 banked)' if (x, y) in banked else '             '}  {' '.join(tags)}")
        if a.list or (a.box and geom(x, y) != a.box): continue
        pts = nodes(x, y)
        if a.labels and not has(name(x, y, None, True), existing) and not all(qname(x, y, k, None) in existing for k in range(4)):
            if a.quadrants:     # 2 December 2026: the whole-box label table fails out of memory (eight boxes, five attempts each); quadrants as for the embeddings
                for k, q in enumerate(QUADS):
                    if qname(x, y, k, None) in existing: continue
                    fc = wc.sampleRegions(collection=nodes(x, y, q), scale=10, geometries=True, tileScale=TILESCALE)
                    t = ee.batch.Export.table.toAsset(fc, description=qname(x, y, k, None), assetId=f"{PREFIX}_{geom(x, y)}q{k}_labels"); t.start(); started.append((qname(x, y, k, None), t.id))
            else:
                fc = wc.sampleRegions(collection=pts, scale=10, geometries=True, tileScale=TILESCALE)
                t = ee.batch.Export.table.toAsset(fc, description=name(x, y, None, True), assetId=f"{PREFIX}_{geom(x, y)}_labels"); t.start(); started.append((name(x, y, None, True), t.id))
        for year in (a.start or []):
            if year == 2023 and (x, y) in banked and not a.banked: continue
            if has(name(x, y, year), existing, x, y, year): continue
            img = embedding(year, x, y)          # no label band: see the note at TILESCALE
            if a.quadrants:
                for k, q in enumerate(QUADS):
                    if qname(x, y, k, year) in existing: continue
                    fc = img.sampleRegions(collection=nodes(x, y, q), scale=10, geometries=True, tileScale=TILESCALE)
                    t = ee.batch.Export.table.toAsset(fc, description=qname(x, y, k, year), assetId=f"{PREFIX}_{geom(x, y)}q{k}_{year}"); t.start(); started.append((qname(x, y, k, year), t.id))
                continue
            fc = img.sampleRegions(collection=pts, scale=10, geometries=True, tileScale=TILESCALE)
            t = ee.batch.Export.table.toAsset(fc, description=name(x, y, year), assetId=f"{PREFIX}_{geom(x, y)}_{year}"); t.start(); started.append((name(x, y, year), t.id))
            time.sleep(0.5)
    if started:
        json.dump(dict(started), open(f'census_tasks_{int(time.time())}.json', 'w'), indent=1)
        print(f'{len(started)} task(s) started; ids banked')
    else:
        print('no task started')

if __name__ == '__main__':
    main()
