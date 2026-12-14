"""radix_eval2.py -- two additions to radix_eval.py: (10, 10, 10, 100) (a two-digit decimal tail), and the 330 mangrove nodes (label 95)
read on the wetland ring of record (their sector distribution). Chart-grade [approx]."""
import numpy as np, json, time
import t30_external as T
from t30_external import record_frames, SEED
import radix_eval as R   # runs its module-level loading only (the evaluation is under its own loop) -- guarded below
rs = np.random.RandomState(SEED); t0 = time.time()
D = R.digits_at(10, 100); out = R.evaluate(D, 'decimal (10, 10, 10, 100)', (len(R.CLS), 10, 10, 100))
T.B2 = 12; T.B3 = 12
rec = record_frames('../t30/sector_frames_global.npz'); fr = rec[90]
m95 = R.y == 95; m90 = R.y == 90
for B in (12, 10):
    T.B2 = B; T.B3 = B
    L2m, _, thm = fr.encode(R.X[m95]); L2w, _, thw = fr.encode(R.X[m90])
    z = np.exp(1j * thm).mean(); zw = np.exp(1j * thw).mean()
    hist = np.bincount(L2m, minlength=B) / m95.sum(); histw = np.bincount(L2w, minlength=B) / m90.sum()
    print(f'B={B}: mangroves (n={m95.sum()}) on the wetland ring: resultant {abs(z):.3f}, mean sector {(np.angle(z) % (2*np.pi)) / (2*np.pi) * B:.2f}; top sectors {np.argsort(-hist)[:3].tolist()} with shares {np.sort(hist)[::-1][:3].round(3).tolist()}; wetland itself resultant {abs(zw):.3f}, its share in those sectors {histw[np.argsort(-hist)[:3]].round(3).tolist()}')
json.dump(out, open('radix_eval2.json', 'w'), indent=1)
