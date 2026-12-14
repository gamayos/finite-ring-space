#!/usr/bin/env python3
"""register_identity.py -- T37-C5 of the 41-landuse blueprint (12 December 2026; protocol deviation D-10, metric M9 and the depth
profile of D47-a). The words of record of 2022, 2023 and 2024 (register_fit.py: the frames of record fitted on 2023, the other years
encoded with them, protocol S3) compared per depth:
  stable cover: WorldCover 2020 (v100) = WorldCover 2021 (v200) at the node (mangroves merged into wetland as in the labels) and no
      Hansen loss in 2019-2024 (global_forest_change_2025_v1_13); the third term of S3, equal Dynamic World annual modes in the three
      years, waits for the 2022 and 2024 modes (D27-a) -- the rule is applied with its two available terms and the run says so;
  change nodes: Hansen loss year 2023 (the change read 2022 -> 2023) or 2024 (read 2023 -> 2024).
  M9: the fraction of stable-cover nodes whose prefix at depth 2 (the hemisphere, the biome digit, L2) is unchanged 2023 -> 2022 and
      2023 -> 2024, threshold 0.95; the fraction of change nodes whose prefix at depth <= 2 changes across the loss, threshold 5x the
      stable-cover change rate; the histogram of the depth of the first changed digit at change nodes against stable nodes (chi-square);
      the full profile of unchanged prefixes at depths 1-8 on stable cover, on change nodes and on every node (D47-a).
Usage: python3 register_identity.py <register_nodes.npz> <external_table.npz> <outdir>. [APPROX]; deterministic."""
import sys, os, json, numpy as np
from scipy.stats import chi2_contingency, chi2 as chi2_dist
from register import prefix_of, DEPTH
def nidx(lon, lat): return np.round((np.asarray(lon) - 0.1) / 0.2).astype(np.int64) * 100000 + np.round((np.asarray(lat) - 0.1) / 0.2).astype(np.int64)

def profile(Wa, Wb):
    return {f'depth_{k}': float(np.mean(prefix_of(Wa, k) == prefix_of(Wb, k))) for k in range(1, DEPTH + 2)}

def first_change(Wa, Wb):
    """the depth of the first digit that differs (1-8), 0 if the words are equal."""
    out = np.zeros(len(Wa), int)
    for k in range(DEPTH + 1, 0, -1):
        out[prefix_of(Wa, k) != prefix_of(Wb, k)] = k
    return out

def main():
    reg_path, ext_path, outdir = sys.argv[1:4]; os.makedirs(outdir, exist_ok=True)
    r = np.load(reg_path); W = r['word']; W22 = r['word2022']; W24 = r['word2024']; ok3 = r['ok3']; lon = r['lon']; lat = r['lat']; y = r['y'].astype(int); y = np.where(y == 95, 90, y)
    E = np.load(ext_path); pos = {int(v): i for i, v in enumerate(nidx(E['lon'], E['lat']))}; ie = np.array([pos.get(int(v), -1) for v in nidx(lon, lat)]); has = ie >= 0
    wc20 = np.full(len(W), -1); wc20[has] = E['wc2020'][ie[has]]; wc20 = np.where(wc20 == 95, 90, wc20)
    loss = np.full(len(W), -1); loss[has] = E['loss13'][ie[has]]
    stable = ok3 & has & (wc20 == y) & ((loss == 0) | (loss < 19) | (loss > 24))
    chg23 = ok3 & has & (loss == 23); chg24 = ok3 & has & (loss == 24)
    out = dict(n=int(len(W)), with_both_years=int(ok3.sum()), with_external=int(has.sum()), stable=int(stable.sum()), change_2023=int(chg23.sum()), change_2024=int(chg24.sum()),
               stable_rule='WorldCover 2020 = 2021 and no Hansen loss 2019-2024 (two of the three terms of S3; the Dynamic World modes of 2022 and 2024 are not banked)')
    out['profile_all_2023_2022'] = profile(W[ok3], W22[ok3]); out['profile_all_2023_2024'] = profile(W[ok3], W24[ok3])
    out['profile_stable_2023_2022'] = profile(W[stable], W22[stable]); out['profile_stable_2023_2024'] = profile(W[stable], W24[stable])
    out['profile_change_2022_2023_loss2023'] = profile(W22[chg23], W[chg23]); out['profile_change_2023_2024_loss2024'] = profile(W[chg24], W24[chg24])
    s22 = out['profile_stable_2023_2022']['depth_2']; s24 = out['profile_stable_2023_2024']['depth_2']
    c23 = 1 - out['profile_change_2022_2023_loss2023']['depth_2']; c24 = 1 - out['profile_change_2023_2024_loss2024']['depth_2']
    stable_change_rate = 1 - 0.5 * (s22 + s24)
    out['M9'] = dict(stable_unchanged_depth2_2023_2022=s22, stable_unchanged_depth2_2023_2024=s24, threshold=0.95, pass_stability=bool(min(s22, s24) >= 0.95),
                     change_rate_depth2_loss2023=c23, change_rate_depth2_loss2024=c24, stable_change_rate_depth2=stable_change_rate,
                     ratio_loss2023=c23 / stable_change_rate if stable_change_rate > 0 else None, ratio_loss2024=c24 / stable_change_rate if stable_change_rate > 0 else None,
                     threshold_ratio=5.0, pass_change=bool(min(c23, c24) >= 5 * stable_change_rate))
    fs = first_change(W[stable], W24[stable]); fc = np.concatenate([first_change(W22[chg23], W[chg23]), first_change(W[chg24], W24[chg24])])
    hs = np.bincount(fs, minlength=DEPTH + 2); hc = np.bincount(fc, minlength=DEPTH + 2)
    tab = np.array([hs, hc]); keep = tab.sum(0) > 0; chi2, p, dof, _ = chi2_contingency(tab[:, keep]); crit = float(chi2_dist.ppf(0.99, dof))
    out['first_changed_digit'] = dict(depths=list(range(0, DEPTH + 2)), stable_2023_2024=hs.tolist(), change_nodes=hc.tolist(), chi2=float(chi2), dof=int(dof), critical_0_01=crit, pass_histogram=bool(chi2 > crit),
                                     share_first_change_at_depth_1_2=dict(stable=float(hs[1:3].sum() / hs.sum()), change=float(hc[1:3].sum() / hc.sum())),
                                     note='depth 0 = the word unchanged; the test is read at p < 0.01 (the statistic against the critical value), no smaller p is stated')
    json.dump(out, open(os.path.join(outdir, 'register_identity.json'), 'w'), indent=1)
    print(f"nodes with both years {ok3.sum()}; stable {stable.sum()}; change nodes {chg23.sum()} (loss 2023) and {chg24.sum()} (loss 2024)")
    for k in ('profile_all_2023_2022', 'profile_all_2023_2024', 'profile_stable_2023_2022', 'profile_stable_2023_2024', 'profile_change_2022_2023_loss2023', 'profile_change_2023_2024_loss2024'):
        print(f"{k:36s} " + ' '.join(f'{v:.3f}' for v in out[k].values()))
    m = out['M9']; print(f"M9: stable unchanged at depth 2: {m['stable_unchanged_depth2_2023_2022']:.3f} / {m['stable_unchanged_depth2_2023_2024']:.3f} (threshold 0.95: {'PASS' if m['pass_stability'] else 'FAIL'}); change at depth <= 2 across the loss: {m['change_rate_depth2_loss2023']:.3f} / {m['change_rate_depth2_loss2024']:.3f} against the stable rate {m['stable_change_rate_depth2']:.3f} (ratios {m['ratio_loss2023']:.2f} / {m['ratio_loss2024']:.2f}; 5x: {'PASS' if m['pass_change'] else 'FAIL'})")
    f = out['first_changed_digit']; print(f"first changed digit, stable: {f['stable_2023_2024']}; change nodes: {f['change_nodes']}; chi2 {f['chi2']:.0f} on {f['dof']} dof against the 0.01 critical value {f['critical_0_01']:.1f}: {'PASS' if f['pass_histogram'] else 'FAIL'}; first change at depth 1-2: stable {f['share_first_change_at_depth_1_2']['stable']:.2f}, change nodes {f['share_first_change_at_depth_1_2']['change']:.2f}")

if __name__ == '__main__':
    main()
