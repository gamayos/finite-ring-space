"""design.py -- the register's design constants, one source for every script (decision D37-a of 11 December 2026, protocol deviation D-9):
the decimal register. Ten classes at the top level (WorldCover's eleven with mangroves, label 95, merged into herbaceous wetland, 90);
ten sectors at each ring level; the tail a two-digit symbol of one hundred; the one-cycle form padded to the primes 13, 17, 29, 101
(each 4k+1, each above its digit's radix). Before D37-a the design was (11, 12, 12, 32) with the primes 13, 17, 29, 37 (D4 of
14 September 2026); the comparison of the two on the census is reports/radix-evaluation-20261211.md."""
B2 = 10            # sectors of the class ring (the second digit)
B3 = 10            # sectors of the next ring (the third digit)
K_TAIL = 100       # symbols of the tail codebook (the fourth and fifth digits, one two-digit symbol)
MERGE = {95: 90}   # WorldCover labels merged at the top level
CLASSES = (10, 20, 30, 40, 50, 60, 70, 80, 90, 100)
NAMES = {10: 'tree', 20: 'shrub', 30: 'grass', 40: 'crop', 50: 'built', 60: 'bare', 70: 'snow', 80: 'water', 90: 'wetland', 100: 'moss'}
RADIX = (len(CLASSES), B2, B3, K_TAIL)   # (10, 10, 10, 100): 100,000 states
PRIMES = (13, 17, 29, 101)
def merge_labels(y):
    import numpy as np
    y = np.asarray(y).copy()
    for a, b in MERGE.items(): y[y == a] = b
    return y
def load_census_02():
    """the Americas census (F4): census_02.npz, or its banked halves census_02_part1.npz and census_02_part2.npz (X, lon, lat)"""
    import numpy as np, os
    if os.path.exists('census_02.npz'): return dict(np.load('census_02.npz'))
    p1, p2 = np.load('census_02_part1.npz'), np.load('census_02_part2.npz')
    return {k: np.concatenate([p1[k], p2[k]]) for k in ('X', 'lon', 'lat')}
