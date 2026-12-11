"""external_lucas.py -- T29, the LUCAS 2022 survey point nearest to every census node within 100 m (protocol F2; decision D26-a of
9 December 2026: the Eurostat microdata EU_LUCAS_2022.csv, 399,652 points).  The point's location is the surveyed GPS position
where recorded (SURVEY_GPS_LAT/LONG), else the theoretical grid point (POINT_LAT/LONG).  Per node: the distance in metres (-1 when
no point lies within 100 m), the point id, the observation type (SURVEY_OBS_TYPE), the land-cover code LC1 with its species code
and the land-use code LU1, as fixed-width strings ('' when none).  Pure numpy and pandas (the Mac VM has no scipy): a 0.01-degree
cell hash and a search of the nine neighbouring cells; the haversine distance on the sphere of radius 6,371,000 m.
Usage: python3 external_lucas.py <EU_LUCAS_2022.csv> <census_03_lonlat.npz> [out.npz]"""
import sys, numpy as np, pandas as pd

R = 6371000.0

def haversine(lon1, lat1, lon2, lat2):
    p1, p2 = np.radians(lat1), np.radians(lat2); dl = np.radians(lon2 - lon1)
    a = np.sin((p2 - p1) / 2) ** 2 + np.cos(p1) * np.cos(p2) * np.sin(dl / 2) ** 2
    return 2 * R * np.arcsin(np.sqrt(np.minimum(a, 1.0)))

def run(csv, nodes, out):
    cols = ['POINT_ID', 'POINT_LAT', 'POINT_LONG', 'SURVEY_GPS_LAT', 'SURVEY_GPS_LONG', 'SURVEY_OBS_TYPE', 'SURVEY_LC1', 'SURVEY_LC1_SPEC', 'SURVEY_LU1', 'SURVEY_DATE']
    L = pd.read_csv(csv, usecols=cols, dtype=str, low_memory=False)
    glat = pd.to_numeric(L['SURVEY_GPS_LAT'], errors='coerce'); glon = pd.to_numeric(L['SURVEY_GPS_LONG'], errors='coerce')
    plat = pd.to_numeric(L['POINT_LAT'], errors='coerce'); plon = pd.to_numeric(L['POINT_LONG'], errors='coerce')
    use_gps = glat.notna() & glon.notna() & (glat.abs() <= 90) & (glon.abs() <= 180) & (glat != 0)
    lat = np.where(use_gps, glat, plat).astype(np.float64); lon = np.where(use_gps, glon, plon).astype(np.float64)
    ok = np.isfinite(lat) & np.isfinite(lon); L = L[ok].reset_index(drop=True); lat = lat[ok]; lon = lon[ok]
    print(f'LUCAS 2022: {len(L)} points with a location ({int(use_gps[ok].sum())} surveyed GPS positions, the rest theoretical points)', flush=True)
    d = np.load(nodes); nlon = d['lon'].astype(np.float64); nlat = d['lat'].astype(np.float64); n = len(nlon)
    cell = lambda lo, la: (np.floor(lo / 0.01).astype(np.int64) + 100000) * 100000 + (np.floor(la / 0.01).astype(np.int64) + 100000)
    pc = cell(lon, lat); order = np.argsort(pc); pc_s = pc[order]
    eu = (nlon > -32) & (nlon < 46) & (nlat > 33) & (nlat < 72)
    dist = np.full(n, -1.0, np.float32); pid = np.full(n, -1, np.int64)
    best = np.full(n, -1, np.int64)
    cand = np.flatnonzero(eu)
    for dx in (-1, 0, 1):
        for dy in (-1, 0, 1):
            c = (np.floor(nlon[cand] / 0.01).astype(np.int64) + 100000 + dx) * 100000 + (np.floor(nlat[cand] / 0.01).astype(np.int64) + 100000 + dy)
            lo = np.searchsorted(pc_s, c, 'left'); hi = np.searchsorted(pc_s, c, 'right')
            for k in np.flatnonzero(hi > lo):
                i = cand[k]; js = order[lo[k]:hi[k]]
                dd = haversine(nlon[i], nlat[i], lon[js], lat[js]); m = int(np.argmin(dd))
                if dd[m] <= 100.0 and (dist[i] < 0 or dd[m] < dist[i]): dist[i] = dd[m]; best[i] = js[m]
    has = best >= 0
    S = lambda col, w: np.array([L[col].iloc[j] if (j >= 0 and isinstance(L[col].iloc[j], str)) else '' for j in best], dtype=f'U{w}')
    pid[has] = pd.to_numeric(L['POINT_ID'], errors='coerce').fillna(-1).astype(np.int64).values[best[has]]
    obs = np.full(n, -1, np.int16); obs[has] = pd.to_numeric(L['SURVEY_OBS_TYPE'], errors='coerce').fillna(-1).astype(np.int16).values[best[has]]
    np.savez_compressed(out, lon=d['lon'], lat=d['lat'], lucas_dist=dist, lucas_point_id=pid, lucas_obs_type=obs,
                        lucas_lc1=S('SURVEY_LC1', 4), lucas_lc1_spec=S('SURVEY_LC1_SPEC', 8), lucas_lu1=S('SURVEY_LU1', 4), lucas_date=S('SURVEY_DATE', 12))
    u, c = np.unique(np.array([s[:1] for s in S('SURVEY_LC1', 4)[has]]), return_counts=True)
    print(f'census nodes with a LUCAS 2022 point within 100 m: {int(has.sum())} of {int(eu.sum())} European nodes; median distance {np.median(dist[has]):.0f} m; LC1 groups {dict(zip(u.tolist(), c.tolist()))}; written {out}')

if __name__ == '__main__':
    a = sys.argv[1:]; run(a[0], a[1], a[2] if len(a) > 2 else 'external_lucas.npz')
