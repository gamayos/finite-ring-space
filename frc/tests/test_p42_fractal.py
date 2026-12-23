"""The ledger file of 42-fractal (frc/ledgers/p42_fractal.py; 22 December 2026) and the fractal theme's primitives it uses
(frc/fractal.py): the arithmetic of ℤ[ζ_p] against its relation, the Gauss sum and the kernels against the definitions,
the laboratory's nearest integer against a direct search, the picture of the Object 13; the ledger's blocks C, E, F and X
green (block G, which takes about a minute, runs in the notebook), every check of them EXACT, its markers on its deciding
checks."""
import re
import unittest
from pathlib import Path

from frc import fractal as FR

ROOT = Path(__file__).resolve().parents[2]


class FractalPrimitivesTest(unittest.TestCase):
    def test_cyclotomic(self):
        p = 13
        one = FR.cz_const(p, 1); zeta = FR.cz(p, 1)
        self.assertTrue(FR.cz_eq([1] * p, FR.cz(p)))                     # 1 + ζ + … + ζ^(p−1) = 0
        self.assertTrue(FR.cz_eq(FR.cz_mul(zeta, FR.cz(p, p - 1)), one))  # ζ ζ^(p−1) = 1
        G = FR.gauss(p)
        self.assertTrue(FR.cz_eq(FR.cz_mul(G, G), FR.cz_const(p, p)))
        self.assertFalse(FR.cz_is_zero(G))

    def test_shell_and_kernels(self):
        S = FR.shell(13)
        self.assertEqual((S["kappa"], S["g"], S["i"] * S["i"] % 13, 2 * S["h"] % 13), (3, 2, 12, 1))
        V, Vb = FR.k_V(S), FR.k_Vbar(S)
        self.assertEqual(V[1][2], S["i"] * (S["h"] - 4 + 4) % 13)
        self.assertEqual(FR.k_Vtr(S)[2][1], V[1][2])
        self.assertEqual(Vb[2][1], -S["i"] * (S["h"] - 4 + 4) % 13)
        with self.assertRaises(ValueError): FR.shell(7)

    def test_nearest_integer(self):
        for k in (1, 3, 5, 6, 10, 43):
            for m in range(-400, 401):
                if k % 2 == 1 or m % 2 == 0:
                    near = min(range(m // k - 2, m // k + 3), key=lambda q: abs(m - q * k))
                    self.assertEqual(FR.register_unit(m, k), near)
        self.assertEqual(FR.nearest_set(6, 4), [1, 2])

    def test_picture_13(self):
        P = FR.picture(13)
        self.assertEqual((P["inside"], P["W"], P["max_product"]), (24, 13, 72))
        self.assertEqual(sum(1 for c in P["count"] if c == 0), 24)
        self.assertEqual(FR.precession(13, 233)["advance"], 4)


class LedgerTest(unittest.TestCase):
    def test_ledger_green_and_marked(self):
        from frc.ledgers import p42_fractal as L
        for b in ("C", "E", "F", "X"): L.R.run_block(b)
        self.assertTrue(L.R.results and all(r["ok"] for r in L.R.results))
        self.assertEqual({r["kind"] for r in L.R.results}, {"EXACT"})
        text = (ROOT / "frc" / "ledgers" / "p42_fractal.py").read_text(encoding="utf-8")
        marked = set(re.findall(r"^\s*# 42:([A-Z]\d+) \(p\d{5}\)\s*$", text, re.M))
        self.assertEqual(marked, set(L.LEDGER))
        for label, key in L.KEYS.items():
            if label in marked: self.assertIn(f"# 42:{label} ({key})", text)


if __name__ == "__main__":
    unittest.main()
