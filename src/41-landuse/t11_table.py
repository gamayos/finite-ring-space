"""t11_table.py -- T11 (E5): the confirmatory table of M1 and M2 per class and held-out continent on the global census, under the
frozen protocol (reports/validation-design.md §4; deviation D-7 for M15). Reads t11_global/t11_results.json (class_frames.py on
nodes_global.npz) and coverage_global.json (coverage_global.py), prints the table with the threshold beside each number and the
support verdict, and applies the claim rule of §6 as qualified by D-7: coherence is claimed for a class only if M1 and M2 pass on
every continent within support that has >= 4 populated sectors; the out-of-support continents are named beside the claim.
Usage: python3 t11_table.py [t11_global/t11_results.json] [coverage_global.json] [--json out.json]. Chart-grade [approx]."""
import json, sys
names = {10: 'tree', 20: 'shrub', 30: 'grass', 40: 'crop', 50: 'built', 60: 'bare', 70: 'snow', 80: 'water', 90: 'wetland', 95: 'mangrove', 100: 'moss'}
M1_CLASSES = (10, 30, 60, 80); M2_CLASSES = (10, 30, 60, 40)
FOLDS = ['North America', 'South America', 'Europe', 'Africa', 'Asia', 'Oceania']

def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    res = json.load(open(args[0] if args else 't11_global/t11_results.json')); cov = json.load(open(args[1] if len(args) > 1 else 'coverage_global.json'))
    out = {}
    print('class    | held-out       | n_tr   n_te  | ring exc  arc | M15 frac support | M1 sectors  r (>=0.8)  |dlat| (<=10)  perm%  | M2 agree (>=0.6) null | verdict')
    for cls in (10, 30, 60, 80, 40, 20, 50, 90):
        for f in FOLDS:
            row = res.get(f, {}).get(str(cls));
            if not row: continue
            c = cov.get(f'{names[cls]}|{f}', {}); frac = c.get('frac_within_10nn'); sup = c.get('support', '-')
            m1 = row.get('M1') or {}; m2 = row.get('M2') or {}
            sec = m1.get('sectors', 0); r = m1.get('r'); dl = m1.get('dlat'); pct = m1.get('perm_pct'); ag = m2.get('agree'); nu = m2.get('null')
            v = []
            if cls in M1_CLASSES and sec >= 4 and r is not None: v.append('M1 ' + ('pass' if (r >= 0.8 and dl <= 10) else 'FAIL'))
            if cls in M2_CLASSES and ag is not None: v.append('M2 ' + ('pass' if ag >= 0.6 else 'FAIL'))
            verdict = ', '.join(v) if v else 'report-only'
            if sup == 'OUT' and v: verdict += ' (out of support: neither)'
            out[f'{names[cls]}|{f}'] = dict(n_train=row['n_train'], n_test=row['n_test'], ring=row['ring'], excess=row['excess'], arc=row['arc'], m15_frac=frac, support=sup,
                                             sectors=sec, r=r, dlat=dl, perm_pct=pct, agree=ag, null=nu, verdict=verdict)
            fs = lambda x, w=5, p=2: (f'{x:{w}.{p}f}' if isinstance(x, (int, float)) else '-'.rjust(w))
            print(f"{names[cls]:8s} | {f:14s} | {row['n_train']:6d} {row['n_test']:5d} | {str(row['ring'])[0]}  {row['excess']:5.2f}  {str(row['arc'])[0]}  | {fs(frac,4)} {sup:4s}       | {sec:2d}      {fs(r)}           {fs(dl,5,1)}          {fs(100*pct if pct is not None else None,5,1)}  | {fs(ag)}            {fs(nu)}  | {verdict}")
    # the claim rule
    print('\nClaim rule (§6, qualified by D-7): per class, M1 and M2 on every continent within support with >= 4 populated sectors')
    for cls in sorted(set(M1_CLASSES) | set(M2_CLASSES)):
        cells = [(f, out[f'{names[cls]}|{f}']) for f in FOLDS if f'{names[cls]}|{f}' in out]
        ins = [(f, o) for f, o in cells if o['support'] == 'in']; outs = [f for f, o in cells if o['support'] == 'OUT']
        ok1 = all((o['r'] is not None and o['r'] >= 0.8 and o['dlat'] <= 10) for f, o in ins if cls in M1_CLASSES and o['sectors'] >= 4)
        ok2 = all((o['agree'] is not None and o['agree'] >= 0.6) for f, o in ins if cls in M2_CLASSES)
        tested = [f for f, o in ins if (cls in M1_CLASSES and o['sectors'] >= 4) or cls in M2_CLASSES]
        claim = 'coherent within support' if (ok1 and ok2 and tested) else 'not claimed'
        print(f"  {names[cls]:8s}: {claim}; within support {tested}; out of support {outs}")
        out[f'claim|{names[cls]}'] = dict(claim=claim, within_support=tested, out_of_support=outs)
    if '--json' in sys.argv: json.dump(out, open(sys.argv[sys.argv.index('--json') + 1], 'w'), indent=1)

if __name__ == '__main__':
    main()
