"""make_nodes_global.py -- the labelled node file for class_frames.py from the global census (T11): X, y (WorldCover), lon, lat, src."""
import numpy as np, sys
from design import merge_labels   # D37-a: mangroves (95) merged into herbaceous wetland (90)
d = np.load(sys.argv[1] if len(sys.argv) > 1 else 'census_03.npz'); keep = d['label'] >= 0
np.savez(sys.argv[2] if len(sys.argv) > 2 else 'nodes_global.npz', X=d['X'][keep].astype(np.float32), y=merge_labels(d['label'][keep].astype(int)), lon=d['lon'][keep], lat=d['lat'][keep], src=d['src'][keep].astype(int))
print('labelled nodes', int(keep.sum()))
