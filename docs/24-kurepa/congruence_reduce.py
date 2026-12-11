#!/usr/bin/env python3
"""Every relation of a log congruence_search_C.log is a consequence of the known ones (24-kurepa, Theorem 6.3).
l = 4m+3: u^2 = 1, the cut law L = U + E + u V, and hm = -2 bq (the class number through the Bernoulli number).
l = 4k+1: u^2 = -1, tau^2 = -1, the cut law L = U + E + u V, and hp om = tau bq (Ankeny, Artin and Chowla).
Each relation is read from the log and reduced modulo a Groebner basis of the ideal that these generate over the
rationals; the remainder must vanish.
Run: python3 congruence_reduce.py CLASS   (reads congruence_search_CLASS.log; needs sympy)"""
import sys
import sympy as sp
cls = int(sys.argv[1])
names = ["u", "U", "V", "A", "L", "E", "W1", "W2", "W3", "hm", "bq", "tau", "om", "hp"]
S = {n: sp.Symbol(n) for n in names}
u = S["u"]
rels = []
for line in open(f"congruence_search_{cls}.log"):
    line = line.strip()
    if not line or line[0] not in "+-": continue
    e = 0
    for term in line.split():
        coef, *fac = term.split("*")
        t = sp.Integer(int(coef))
        for f in fac:
            if f != "1": t *= S[f]
        e += t
    rels.append(e)
if cls % 4 == 3:
    G = [u ** 2 - 1, S["L"] - S["U"] - S["E"] - u * S["V"], S["hm"] + 2 * S["bq"]]
    gens = [S[n] for n in ["L", "hm", "u", "U", "V", "A", "E", "W1", "W2", "W3", "bq"]]
else:
    G = [u ** 2 + 1, S["tau"] ** 2 + 1, S["L"] - S["U"] - S["E"] - u * S["V"], S["hp"] * S["om"] - S["tau"] * S["bq"]]
    gens = [S[n] for n in ["L", "hp", "u", "tau", "om", "U", "V", "A", "E", "W1", "W2", "W3", "bq"]]
GB = sp.groebner(G, *gens, order="lex")
bad = 0
for e in rels:
    _, r = GB.reduce(sp.expand(e))
    if r != 0: bad += 1; print("NEW:", e, " remainder:", r)
print(f"class {cls} mod 8: relations read {len(rels)}; not a consequence of the known relations: {bad}")
