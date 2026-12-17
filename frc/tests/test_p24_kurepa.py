"""The ledger file of 24-kurepa (frc/ledgers/p24_kurepa.py; 9 December 2026) and the kurepa theme's primitives it uses
(frc/kurepa.py): the residues of the three counts against the integers, the walks against the greatest common divisor,
the counts of permutations against direct enumeration, the vectors of a shell against their defining relations, the bounded
sentence against the walk it states; the ledger green, every check EXACT, its markers on its deciding checks."""
import re
import unittest
from itertools import permutations
from math import factorial, gcd
from pathlib import Path

from frc import kurepa as KU

ROOT = Path(__file__).resolve().parents[2]


class KurepaPrimitivesTest(unittest.TestCase):
    def test_residues_against_integers(self):
        K, F = KU.integers(30)
        self.assertEqual(K[:6], [0, 1, 2, 4, 10, 34])
        for m in (2, 4, 7, 13, 60, 169):
            self.assertEqual(KU.left_factorials(m, 30), [k % m for k in K])
            self.assertEqual(KU.factorials(m, 30), [f % m for f in F])
        D = [KU.derangement_number(n) for n in range(9)]
        self.assertEqual(D, [1, 0, 1, 2, 9, 44, 265, 1854, 14833])
        for m in (5, 13, 49): self.assertEqual(KU.derangements(m, 8), [d % m for d in D])
        with self.assertRaises(ValueError): KU.integers(KU.INTEGER_RANGE + 1)

    def test_walks_and_laws(self):
        for n in range(1, 25):
            for s in range(n): self.assertEqual(KU.walk_cycles(s, n), gcd(s, n) if s else n)
        self.assertEqual(KU.joint_cycles(6, 4), 2)
        for n in range(2, 7):
            fixed_free = sum(1 for s in permutations(range(n)) if all(s[i] != i for i in range(n)))
            self.assertEqual(fixed_free, KU.derangement_number(n))
            self.assertEqual(KU.single_cycles(n), factorial(n - 1))
            self.assertEqual(KU.short_cycle_derangements(n), KU.derangement_number(n) - factorial(n - 1))

    def test_shell(self):
        S = KU.Shell(13)
        self.assertEqual((S.K, S.A()), KU.residues_K_A(13))
        self.assertEqual(KU.residues_K_A(13), (10, 0))
        self.assertEqual(KU.residues_K_A(173), (104, 89))
        P = S.P()
        self.assertTrue(all((P[(z - 1) % 13] - 1 - z * P[z]) % 13 == 0 for z in range(13)))
        self.assertEqual(P[0], S.K)
        self.assertEqual(KU.bell(6, 10 ** 6), [1, 1, 2, 5, 15, 52, 203])
        u, s, U, Vq = S.mirror()
        self.assertEqual((u * u - s) % 13, 0)
        self.assertEqual((S.K - U - u * Vq) % 13, 0)

    def test_sentence(self):
        for l in range(2, 8):
            value, top = KU.sentence_value(l)
            self.assertEqual(value, KU.residues_K_A(l)[0] != 0)
            self.assertEqual(top, l * l - 1)
            self.assertEqual(KU.sentence_value(l, l * l)[0], value)
            self.assertEqual(KU.walk_terms(l)[0], KU.residues_K_A(l)[0])
        self.assertFalse(KU.sentence_value(2)[0])                       # K(2) = 2

    def test_model(self):
        first, coherent = KU.first_failure_model({23, 41}, 60)
        self.assertEqual((first, coherent), (23, [3, 5, 7, 11, 13, 17, 19]))


class KurepaLedgerTest(unittest.TestCase):
    def test_ledger_green_and_kinds(self):
        from frc.ledgers import p24_kurepa as L
        for b in sorted(L.BLOCK): L.R.run_block(b)
        self.assertTrue(L.R.summary(write=False, expect=list(L.LEDGER)))
        self.assertEqual(len(L.LEDGER), 47)
        recs = {r["id"]: r for r in L.R.results}
        self.assertEqual(set(L.LEDGER), set(recs))
        for cid, r in recs.items():
            self.assertEqual(r["kind"], "EXACT", cid)
            self.assertTrue(r["ok"], cid)

    def test_markers_and_keys(self):
        from frc.ledgers import p24_kurepa as L
        src = (ROOT / "frc" / "ledgers" / "p24_kurepa.py").read_text(encoding="utf-8")
        marks = L.R.markers()
        for pred, cid in L.PREDICATES.items():
            self.assertIn(pred, marks, pred)
            key = L.KEYS[pred.split(":")[1]]
            self.assertRegex(src, rf"# {re.escape(pred)} \({key}\)")
        self.assertEqual(len(set(L.KEYS.values())), len(L.KEYS))
        self.assertTrue(all(re.fullmatch(r"p24\d{3}", k) for k in L.KEYS.values()))


if __name__ == "__main__":
    unittest.main()
