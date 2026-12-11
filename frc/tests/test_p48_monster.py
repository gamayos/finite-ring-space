"""The ledger file of 48-monster (frc/ledgers/p48_monster.py; 11 December 2026) and the countlaw theme's primitives it
uses (frc/countlaw.py): the reduced forms against a direct search, the count by residues against the count of forms, the
laws of a shell against their formulas, the extension against its norm; the ledger green, every check EXACT, its markers
on its deciding checks."""
import re
import unittest
from pathlib import Path

from frc import countlaw as CL

ROOT = Path(__file__).resolve().parents[2]


class CountLawPrimitivesTest(unittest.TestCase):
    def test_forms_against_search(self):
        for p in (5, 13, 17, 29, 37, 41, 53, 101, 173):
            direct = [(a, b, c) for a in range(1, p + 1) for b in range(-a, a + 1) for c in range(a, p + b * b + 1)
                      if a * c == p + b * b and -a < 2 * b <= a and (c > a or b >= 0)] if p < 60 else None
            if direct is not None: self.assertEqual(sorted(direct), sorted(CL.reduced_forms(p)))
            self.assertEqual(CL.forms_by_residue(p, p), CL.forms(p))
        self.assertEqual([CL.forms(p) for p in (5, 13, 17, 29, 37, 41, 53, 101, 173)], [2, 2, 4, 6, 2, 8, 6, 14, 14])
        self.assertEqual([CL.invariants(k) for k in range(1, 8)], [1, 1, 1, 2, 2, 2, 3])
        with self.assertRaises(ValueError): CL.capacity(7)

    def test_roots_and_divisors(self):
        self.assertEqual([CL.divisors(a) for a in (1, 2, 6, 12, 60, 129)], [1, 2, 4, 6, 12, 4])
        self.assertEqual((CL.roots(2, 13), CL.roots(7, 13), CL.roots(15, 101)), (1, 2, 4))
        self.assertEqual((CL.largest_a(12481), CL.largest_a(12473), CL.bits(129), CL.bits(128)), (129, 128, 8, 8))

    def test_laws(self):
        for p in (5, 13, 29):
            suc, inv, pro = CL.laws(p)
            for x in range(1, p):
                self.assertEqual(inv[x] * x % p, p - 1)
                if x != p - 1: self.assertEqual(pro[x] * (x + 1) % p, p - 1)
            self.assertEqual((inv[0], inv[p], suc[p], pro[p - 1], pro[p]), (p, 0, p, p, 0))
        self.assertEqual([CL.genus(p) for p in (5, 13, 17, 29, 37)], [0, 0, 1, 2, 2])

    def test_core_counts(self):
        # the cycles of the inversion and of the product as the core counts them, each cycle by its least index
        # (`#eval` of FRC.ShellMap.inversionCycles and FRC.ShellMap.productCycles, lean/FrcCore/Theme/ShellMap.lean)
        core = {5: (4, 2), 13: (8, 6), 17: (10, 6), 29: (16, 10), 37: (20, 14), 173: (88, 58)}
        for p, (e, f) in core.items():
            suc, inv, pro = CL.laws(p)
            self.assertEqual((len(CL.cycles(inv)), len(CL.cycles(pro))), (e, f))
            self.assertEqual(2 * e, p + 3)
            self.assertEqual(2 + e + f + 2 * -(-((p - 1) // 4) // 3), p + 5)          # N = ⌈κ/3⌉

    def test_extension(self):
        p = 13; nu = CL.nonsquare(p)
        self.assertEqual(nu, 2)
        z = (3, 5)
        self.assertEqual(CL.ext_mul(z, CL.conj(z, p), p, nu), (CL.norm(z, p, nu), 0))
        self.assertEqual(CL.ext_pow(z, p, p, nu), CL.conj(z, p))
        self.assertEqual((CL.left_factorial(13), CL.cut_exponential(12, 13)), (10, 3))


class LedgerTest(unittest.TestCase):
    def test_ledger_green_and_marked(self):
        from frc.ledgers import p48_monster as L
        for b in sorted(L.BLOCK): L.R.run_block(b)
        self.assertTrue(L.R.results and all(r["ok"] for r in L.R.results))
        self.assertEqual({r["kind"] for r in L.R.results}, {"EXACT"})
        self.assertEqual(sorted({r["id"] for r in L.R.results}), sorted(L.LEDGER))
        text = (ROOT / "frc" / "ledgers" / "p48_monster.py").read_text(encoding="utf-8")
        marked = set(re.findall(r"^\s*# 48:([A-Z]\d+) \(p48\d{3}\)\s*$", text, re.M))
        self.assertEqual(marked, set(L.LEDGER))
        for label, key in L.KEYS.items():
            if label in marked: self.assertIn(f"# 48:{label} ({key})", text)


if __name__ == "__main__":
    unittest.main()
