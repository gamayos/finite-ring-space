"""frc.chart_fractal — 42-fractal's continuum comparison in floating point (chart tier; 22 December 2026).

The chart theme holds the readings against the continuum, the only place where floats appear (frc/themes.py). This file
iterates z ↦ z² + c in floating point at the parameters c = (a + bi)/κ of the plane of a shell r = 4κ + 1, with the
escape test of the exact picture (a coordinate leaves [−2, 2]), for at most 20000 steps, and compares the verdict with
the exact picture of frc/fractal.py (42:G2). An orbit of the float map that returns exactly to one of its points is
periodic and stays inside for every later step, so Brent's search on the float orbit stops it early with the verdict of
the full 20000 steps. The file uses no import beyond the framework: Python's floats are IEEE double precision, as were
the laboratory's (42-fractal-20260915/reports/rebuild-20261222/chart.js), and the operations are the same in the same
order.
"""
from frc import fractal as FR

KMAX = 20000


def chart_inside(cx, cy, kmax=KMAX):
    """1 when the float orbit of 0 under z ↦ z² + c stays in the square |Re|, |Im| ≤ 2 for kmax steps, else 0."""
    x = y = 0.0; tx = ty = None; power = lam = 1; k = 0
    while k < kmax:
        k += 1
        nx = x * x - y * y + cx; y = 2 * x * y + cy; x = nx
        if x > 2 or x < -2 or y > 2 or y < -2: return 0
        if x == tx and y == ty: return 1
        if power == lam: tx, ty = x, y; power *= 2; lam = 0
        lam += 1
    return 1


def comparison(r, pic=None, kmax=KMAX):
    """The exact picture of r against the float iteration: agreements, disagreements, and the disagreements with a
    float verdict of the other kind at most two cells away along a row or a column."""
    pic = pic or FR.picture(r); k, H, W = pic["kappa"], pic["H"], pic["W"]; n = W * W
    ex = [1 if c == 0 else 0 for c in pic["count"]]
    ch = [chart_inside((idx % W - H) / k, (idx // W - H) / k, kmax) for idx in range(n)]
    agree = sum(1 for j in range(n) if ex[j] == ch[j]); near = 0
    for idx in range(n):
        if ex[idx] == ch[idx]: continue
        a, b = idx % W, idx // W
        for da, db in ((1, 0), (-1, 0), (0, 1), (0, -1), (2, 0), (-2, 0), (0, 2), (0, -2)):
            aa, bb = a + da, b + db
            if 0 <= aa < W and 0 <= bb < W and ch[bb * W + aa] != ch[idx]:
                near += 1; break
    return dict(r=r, pixels=n, exact_inside=sum(ex), chart_inside=sum(ch), agree=agree, disagreements=n - agree,
                near_boundary=near, share=agree / n)
