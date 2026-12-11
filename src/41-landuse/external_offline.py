"""external_offline.py -- T29, the offline datasets of the external table (protocol F2), sampled at every census node in numpy:
  koppen       the Koeppen-Geiger present-day class, Beck et al. 2018, 1 km (Beck_KG_V1_present_0p0083.tif, 1-30 by legend.txt;
               0 ocean/no data -> -1), and koppen_conf, the map's confidence (Beck_KG_V1_present_conf_0p0083.tif, per cent);
  sacks_<crop>_plant, _harvest, _plant_range   the Sacks et al. 2010 crop calendar, 5 arcmin, gap-filled files, day of year
               (1-365; -1 where the grid has no value), for each of the 25 crop files; the dominant crop per node is chosen by
               the consumer (T15) from CDL / LUCAS where they exist and from harvested area elsewhere.
Nearest-cell sampling (the node is a 10 m pixel; the grids are 1 km and 9 km).  Writes external_offline.npz, merged into
external_table.npz by external_sample.py --finish-offline.  Deterministic; [approx] in the chart (the grids are the authors').
Usage: python3 external_offline.py <census_03_lonlat.npz> <Beck dir> <Sacks dir> [out.npz]"""
import numpy as np, sys, os, glob, tifffile
from scipy.io import netcdf_file

def sample_beck(path, lon, lat):
    img = tifffile.imread(path)                       # (21600, 43200), origin (-180, 90), 1/120 degree
    r = np.clip(np.floor((90.0 - lat) * 120).astype(int), 0, img.shape[0] - 1); c = np.clip(np.floor((lon + 180.0) * 120).astype(int), 0, img.shape[1] - 1)
    return img[r, c].astype(np.int16)

def sample_sacks(path, lon, lat):
    f = netcdf_file(path, 'r', mmap=False); la = f.variables['latitude'][:]; lo = f.variables['longitude'][:]
    r = np.clip(np.round((la[0] - lat) / (la[0] - la[1])).astype(int), 0, len(la) - 1); c = np.clip(np.round((lon - lo[0]) / (lo[1] - lo[0])).astype(int), 0, len(lo) - 1)
    out = {}
    for var, name in (('plant', 'plant'), ('harvest', 'harvest'), ('plant.range', 'plant_range')):
        v = f.variables[var][:][r, c].astype(np.float64); v[v > 1e19] = np.nan; out[name] = np.where(np.isnan(v), -1, np.round(v)).astype(np.int16)
    return out

def run(nodes, beck, sacks, out):
    d = np.load(nodes); lon = d['lon'].astype(np.float64); lat = d['lat'].astype(np.float64); n = len(lon); res = {}
    k = sample_beck(os.path.join(beck, 'Beck_KG_V1_present_0p0083.tif'), lon, lat); res['koppen'] = np.where(k == 0, -1, k).astype(np.int16)
    res['koppen_conf'] = sample_beck(os.path.join(beck, 'Beck_KG_V1_present_conf_0p0083.tif'), lon, lat)
    u, cnt = np.unique(res['koppen'], return_counts=True); print(f'koppen: {(res["koppen"] > 0).sum()} of {n} nodes classed; classes {dict(zip(u.tolist(), cnt.tolist()))}')
    for path in sorted(glob.glob(os.path.join(sacks, '*.crop.calendar.fill.nc'))):
        crop = os.path.basename(path).replace('.crop.calendar.fill.nc', '').replace('.', '_').lower(); s = sample_sacks(path, lon, lat)
        for name, v in s.items(): res[f'sacks_{crop}_{name}'] = v
        print(f'sacks {crop}: planting date at {(s["plant"] > 0).sum()} nodes')
    np.savez_compressed(out, lon=d['lon'], lat=d['lat'], **res); print('written', out, len(res), 'columns')

if __name__ == '__main__':
    a = sys.argv[1:]; run(a[0], a[1], a[2], a[3] if len(a) > 3 else 'external_offline.npz')
