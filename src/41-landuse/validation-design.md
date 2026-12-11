# 41-landuse: validation protocol (T31)

14 September 2026. **Status: frozen on this date, before the global census (T07) and the external table (T29) exist.** This document fixes every choice that could otherwise be tuned to an outcome: the sampling frames, the folds, the frame-fitting rule and its hyperparameters, the metrics with their thresholds, nulls and baselines, and the reporting rules. Every number in §6 of the paper is computed under it. Changes after this date are logged in §9 with their reason and are reported in the paper as deviations. The SHA-256 of this file at freeze is recorded in `validation/validation-design.sha256` and in the episode ledger.

Development data, declared: the fourteen-tile sample (n = 27,910; `validation/sample_tiles.npz`) and the unlabelled Americas census (n = 112,559; `validation/census_02_part1/2.npz`) were used to discover the structure reported in `ring-reading-feasibility-20260913.md` and `ring-reading-hierarchy-20260914.md`. Every threshold below that was informed by those results is marked (dev). The confirmatory numbers of the paper come from data that this protocol holds out.

## 1. Sampling frames

**F1 — the global census (T07).** A 0.2° grid over land, latitude 60°S to 80°N, one 10 m pixel per node, the AlphaEarth 2023 annual mosaic (64 bands), the WorldCover 2021 v200 `Map` band at the same pixel, and the 2022 and 2024 embeddings at the same nodes. Node identity is the grid coordinate. Nodes with any missing band are dropped and counted. Expected size ≈ 3.5×10⁵ land nodes. Frozen when complete: the export's hash is recorded and the file is never re-sampled.

**F2 — the external table (T29).** At every F1 node: Köppen–Geiger class (Beck et al. 2018, 1 km, present-day map), CORINE 2018 level-3 code where CORINE exists (100 m), USDA CDL 2023 crop code where CDL exists (30 m), the nearest EU LUCAS 2022 survey point within 100 m (class and distance), canopy height (GLAD 2020 30 m; GEDI where the user prefers, decided before T29 runs), JRC Global Surface Water seasonality (months, 1984–2021), GHSL built-up characteristics (2018, 10 m), Hansen forest-loss year (v1.11), Dynamic World 2022, 2023, 2024 annual-mode labels. Missing values are missing, not imputed.

**F3 — the test regions (T17, D8).** Three regions for the 10 m products and the external checks at full resolution, chosen by the criteria below before any encoding of them is seen: (a) one European country with complete CORINE 2018 and LUCAS 2022 coverage, not intersecting any development tile (the alps and iberia tiles exclude Switzerland/Austria/north Italy and central Spain) — default Poland; (b) one US region with CDL coverage not intersecting the corn-belt tile (Iowa) — default the California Central Valley (Sacramento and San Joaquin valleys, county set fixed at D8); (c) one tropical region with Hansen loss and canopy-height coverage not intersecting the amazon, java or sundarbans tiles — default the state of Mato Grosso, Brazil. F1 nodes inside a test region are excluded from every frame fit (§3); the regions are pure hold-out.

**F4 — development data (seen).** The tile sample and the Americas census. Used for nothing confirmatory. The Americas fold of §2 is evaluated like every other fold and is flagged in the paper as seen unlabelled during development.

## 2. Folds

**S1 — continental folds (coherence, E5; Köppen, E4).** Seven folds by fixed Natural Earth continent polygons: North America (including Central America and the Caribbean), South America, Europe (to the Urals), Africa, Asia, Oceania, and Antarctica/Greenland ice (reported, not thresholded). For each fold the frames of every class are fitted on the other folds' F1 nodes and the metrics are computed on the held-out fold. Per-class metrics require ≥ 400 held-out nodes of that class in the fold; smaller cells are reported without threshold.

**S2 — country folds (external checks, E10–E15).** The three F3 regions are held out of all frame fits; the frames used on them are fitted on all F1 nodes outside the regions. Inside Europe, CORINE metrics are additionally computed on the non-test European nodes under the S1 Europe fold (frames fitted outside Europe), and the two numbers are both reported.

**S3 — year folds (temporal, E8, E16).** Frames are fitted on 2023 only. The 2022 and 2024 embeddings at the same nodes are encoded with the 2023 frames. *Stable cover*: nodes with WorldCover 2020 (v100) = WorldCover 2021 (v200), no Hansen loss in 2019–2024, and equal Dynamic World annual-mode labels in 2022, 2023, 2024. *Change nodes*: Hansen loss year 2023 or 2024 (forest → non-forest between the encoded years). The L1 digit for temporal tests is the embedding classifier (§3, rule R6), since WorldCover has one year; the WorldCover-raster L1 is reported for 2023 only.

**S4 — spatial blocks (internal metrics, E2, E3, F5).** Inside each test region, pixels are assigned to 0.5° blocks; internal metrics use block-wise splits (train on 70 % of blocks, evaluate on 30 %, seed 13, five repetitions, mean reported). Random pixel splits are not used for any reported number.

## 3. The frame-fitting rule and its hyperparameters (fixed)

Per WorldCover class, on the training nodes of the fold only:

R1. Class mean μ_c; residuals x − μ_c; PCA with eight components (seed 13).
R2. The ring criterion: the phase θ₀ of the top eigenplane; the ladder — for planes 1–3, the integer m ∈ [−6, 6]∖{0} maximising the resultant of θ_k − mθ₀; the permutation null (seed 13, one permutation of θ₀). The level is a **ring** if the plane-1 excess (resultant minus null) ≥ 0.30 (dev); otherwise the level is **unordered** and its digit is a k-means index at the same branching.
R3. Sector rule: B₂ = 12 sectors (D4 may replace this by density-minimum boundaries, decided before T11 runs; whichever rule D4 fixes applies to every class); origin at the largest density gap of θ₀ on the training nodes (arcs, gap ≥ 60°) or at the training circular mean (circles); the arc/circle status is decided on the training nodes by the 36-bin support rule of the hierarchy note (gap > 60° → arc).
R4. The second ring: residual after removing planes 0–1 (the ring and its harmonic plane); PCA with four components; the same criterion R2 with the same threshold; B₃ = 12.
R5. Tail: k-means, K = 32, seed 13, on a subsample of ≤ 8,000 training nodes per class.
R6. L1 for the products: the WorldCover 2021 raster for 2021-anchored maps (D3); for multi-year tests and where the raster is absent, a 10-nearest-neighbour classifier (cosine) trained on the fold's training nodes.
R7. θ_eff = 0.021 rad throughout (40-hyper E7); ladder harmonics m ∈ [−6, 6]; no other hyperparameter exists.

Nothing in R1–R7 is tuned on held-out data. If a class has fewer than 400 training nodes in a fold its frame is not fitted and its metrics are not computed.

## 4. Pre-registered metrics, thresholds, nulls and baselines

Each metric names its estimand, the fold family, the threshold that counts as passing, the null, and the baseline. "Parity" means the ring reaches at least 0.9 of the baseline's value. All thresholds are fixed here; those marked (dev) were informed by the development data.

**M1 — Sector–climate coherence (E5).** Per class and held-out continent: the per-sector median |latitude| on the held-out fold against the same on the training folds (sectors populated by ≥ 40 nodes on both); Pearson r and mean |Δ|. Pass: r ≥ 0.8 and mean |Δ| ≤ 10° (dev) for tree, grass, bare and water on every continent with ≥ 4 populated sectors; crop, shrub, built, and the small classes reported without threshold. Null: sector labels permuted within class (1,000 draws); the observed r's percentile reported.

**M2 — Frame agreement (C5).** Per class and held-out continent: the resultant of θ_train − s·θ_heldout over held-out nodes, s ∈ {+1, −1}, where θ_heldout comes from a frame fitted on the held-out continent alone. Pass: ≥ 0.6 (dev) for tree, grass, bare, crop. Null: the same statistic with θ_heldout permuted.

**M3 — Köppen–Geiger (E4).** Per class, on held-out continents with training-fold frames: I(sector; Köppen class) / H(Köppen | class). Pass: ≥ 0.6 for tree, grass, crop, bare; every populated sector has a dominant Köppen group (A, B, C, D, E) with share ≥ 0.5. Null: sectors permuted within class. Baseline: k-means with B₂ clusters within class on the same training nodes — parity required, and the ring's added property reported separately: Köppen groups that are climatically adjacent (A–C, C–D, D–E, B–C) sit at smaller sector distance than non-adjacent ones (one-sided Mann–Whitney, p < 0.01).

**M4 — CORINE (E10).** Within Europe (S1 Europe fold and the S2 test country, both reported): per WorldCover class, NMI(L2; CORINE level 2) and NMI(L3; CORINE level 3), with the CORINE codes crosswalked to WorldCover classes by the fixed table of App. B (CORINE classes that map to more than one WorldCover class are excluded). Pass: parity with k-means at equal branching at both levels; adjacency: CORINE level-3 classes sharing a level-2 parent are at smaller ring distance than those with different parents (one-sided Mann–Whitney, p < 0.01) for tree (CORINE 3.1.x) and crop (2.x.x).

**M5 — Crop types (E11).** On the US and European test regions: the crop-class digits (L2, L2·L3) against CDL crop groups (the fixed grouping of App. B: cereals, oilseeds, pulses, root and vegetable, orchard and vine, rice, forage and pasture, fallow) and LUCAS crop classes (B-codes grouped the same way). Adjusted mutual information and majority-purity; pass: parity with k-means at equal branching; adjacency: crop types of one group at smaller ring distance than across groups (p < 0.01).

**M6 — Canopy height (E12).** On tree nodes of held-out continents and the tropical test region: R² of canopy height explained by sector means at L2 and at L2·L3; the Spearman correlation between sector index (unwrapped from the arc's origin) and median height. Report-only, with the k-means baseline; no pass threshold (no development number exists).

**M7 — Water seasonality (E13).** Water nodes: JRC seasonality ≥ 10 months (permanent) against < 10 (seasonal); AUC of the best monotone sector rule and of a k-means rule at equal branching. Report-only with baseline.

**M8 — Built-up (E14).** Built nodes: GHSL residential/non-residential and density classes against the built digits; purity and AMI with the k-means baseline. Report-only.

**M9 — Temporal stability and change (E8, E16).** Stable-cover nodes: fraction with unchanged L1·L2 prefix 2023 → 2022 and 2023 → 2024. Pass: ≥ 0.95 (dev, from 40-hyper E17's drift ratios). Change nodes: fraction with L1 or L2 change; pass: ≥ 5× the stable-cover rate. The digit-depth histogram of the first changed digit at change nodes against stable nodes (χ², p < 0.01).

**M10 — Aggregation (E7).** In the test regions: the register of the renormalised mean of 10×10 and 100×100 pixel windows against the majority L1·L2 prefix of the window's pixels. Pass: agreement ≥ 0.9 at 100 m, ≥ 0.8 at 1 km for tree, grass, crop, bare.

**M11 — Prefix purity and the ring property (E2, E3).** Test regions, S4 blocks: the fraction of a pixel's ten nearest 64-D neighbours (cosine) sharing its L1, its L1·L2 within ±1 sector, its L1·L2·L3. Pass: ≥ 0.85 within ±1 at L2 (dev). Ring property: for every class with ≥ 8 populated sectors, the Spearman correlation between sector distance (1–6) and mean sector-centroid cosine ≤ −0.9 (dev).

**M12 — Retrieval by prefix (F5).** Test regions: recall@10 of the 64-D nearest neighbours among pixels sharing the prefix, per level, against product quantisation (4 × 256) at 32 bits. Report-only with baseline.

**M13 — Product decode (E9).** The Earth Engine band decodes to the reference encoding on the F1 nodes inside each test region: agreement ≥ 0.99 at every digit.

**M14 — Baselines at matched budgets (E6).** Hierarchical k-means tree, product quantisation, PCA codes and the Dynamic-World-probability hierarchy, each at the register's bit budget, on the same folds and blocks, reported beside every metric where a baseline is defined.

## 5. Multiplicity and reporting

Confirmatory tests with a pass threshold: M1 (four classes × six continents), M2 (four classes × six continents), M3 (four classes), M4 (two levels; two adjacency tests), M5 (two regions; one adjacency test each), M9 (two), M10 (four classes × two scales), M11 (one purity; up to eleven ring-property tests), M13 (three regions). All are reported, passed or failed, in one table in §6 with the threshold beside each number. Adjacency and permutation tests use p < 0.01 without further correction; the number of such tests (≤ 30) is stated in the table's caption. Report-only metrics (M6–M8, M12) carry no pass/fail and are not used to support any claim beyond their stated number. No threshold is altered after the data are seen; a threshold found unreachable is reported as failed and discussed.

Confidence intervals: spatial block bootstrap (2° blocks, 500 draws) for every fold-level number; the effective sample size after autocorrelation is stated where a p-value is quoted (the haircut of 40-hyper E11).

## 6. What the paper may claim, keyed to outcomes

Global coherence of the climate layer is claimed for a class only if M1 and M2 pass on every continent with ≥ 4 populated sectors. The climate reading of the layer is claimed only if M3 passes. The type layer (L3 as type) is claimed only if T14's own criterion passes and M5 reaches parity with the ring adjacency significant. Otherwise the paper states the negative result at the same length as a positive one would have taken.

## 7. Data freeze and provenance

F1 and F2 are frozen at completion with SHA-256 hashes recorded in `validation/README.md`; frames per fold are frozen as `frames/<fold>/` with hashes; the encoded products carry the frame hash in their metadata. Any re-export replaces the data only if the previous export was defective, and the reason is logged in §9.

## 8. Order

This protocol precedes T07's completion, T11's first run and T29. T11 and T30 read this document, not the reports, for every threshold. The colour system and the figure scripts (T27) do not depend on any threshold and may proceed.

## 9. Deviations log

(none at freeze; the freeze hash of §§1–8 as frozen on 14 September 2026 is 70eecbb0869d44649826fc13b244a5d0f766d2bfe8886402b84232f692060f9e — entries below change only this section)

**14 September 2026, T11 rehearsal on F4** (`reports/t11-execution-20260914.md`).
D-1. Continental folds (S1) by the fixed coordinate rule in `validation/class_frames.py` (`continent`) instead of Natural Earth polygons, which are not reachable from the execution environment; Turkey → Asia, Tunisia → Africa, Greenland → North America, Antarctica excluded. Replaced by the polygons before the confirmatory run if they become reachable; otherwise the rule of record.
D-2. The Americas census labels were fetched after the census by interactive point sampling of the WorldCover raster at the banked coordinates (`validation/census_labels.py`), not exported with it as F1 specifies; 1,397 of 112,559 nodes (1.2 %) returned no label and are dropped.
D-3. The run of 14 September is on F4 (seen data): a rehearsal of the pipeline and a diagnosis of its behaviour; it neither passes nor fails T11. The confirmatory run is on F1.
D-4. M3 is not computed until the external table (T29) exists.
Proposed 14 September (decision D10, blueprint §5): a report-only fold statistic M15 (training-pool coverage) and a rule for cells out of support — taken 1 December 2026 as D10-a and entered below as D-7, before T07 completes.

**1 December 2026, the state record `reports/state-9-system-20261201.md`, decisions D3-a and D4-a.**
D-5. A report-only metric M16, the spectrum certificate of T33: on the frame of the frozen rule R1–R5, per class and ring level, the Gram of the twelve unit sector centroids (sectors below 20 nodes excluded), its cyclic-distance profile, the DFT shares s_k of the profile and the harmonic share h = (s₂ + s₃)/(1 − s₀), against the Gaussian control of the class's mean and covariance under the same rule; the circulant share R² and the mode purity of the top eigenvector pair reported as diagnostics. Report line: h ≥ 0.05 on the field and ≤ 0.02 on the control at L2 for every class declared a ring; h reported at L3. The script `validation/seriation_spectrum.py`; the development-data run of 1 December (C10 of the blueprint) is a rehearsal, not confirmatory. R1–R7 and M1–M14 are not touched.
D-6. Y2 is restated (blueprint §3, T15): the hypothesis under test on the year folds (S3) is the identity of the ring digit on stable cover up to the floor's rate, with a uniform rotation of the ring (one multiplier for every sector) as the excluded alternative; the former form, a content-conditioned fixed shift, is retired. The statistic of T15 (the distribution of digit changes conditioned on the 2023 digit) is unchanged; its reading is.

**1 December 2026, decision D10-a (blueprint §5; proposed in `reports/t11-execution-20260914.md` §6).**
D-7. A report-only fold statistic M15, training-pool coverage: per class and held-out fold, the median cosine from a held-out node to its nearest training node of the class, and the fraction of held-out nodes within the class's training 10-NN radius (at most 30,000 training and 10,000 held-out nodes, seed 13; `validation/coverage.py`), computed and recorded for every fold before M1–M3 are run. A cell whose coverage fraction is below 0.10 is reported as out of support and counts as neither a pass nor a failure of M1–M2; the number of such cells is stated in the caption of the paper's §5 table. The claim rule of §6 reads with this qualification: global coherence of the climate layer is claimed for a class only if M1 and M2 pass on every continent within support that has ≥ 4 populated sectors, and the out-of-support continents are named beside the claim. T07's execution report computes M15 for every class × continent before anything else. T18 records, for every product pixel, whether its nearest census node of its class lies within the class's 10-NN radius, as the support bit of the confidence layer. R1–R7 and the thresholds of M1–M2 are not touched.

**11 December 2026, decision D30-a (`reports/t13-execution-20261211.md` §5; the author's reply of 11 December).**
D-8. The reading of a thresholded metric computed on more than one fold: M3, and M4, M5 and M9 where they are computed per fold, pass only if they pass on every fold within support, as M1 and M2 are read (D-7's out-of-support rule applies to them as to M1–M2); the pooled figure over the folds within support is reported beside the per-fold figures and supports no claim. The claim rule of §6 reads: the climate reading of the layer is claimed only if M3 passes on every continent within support for tree, grass, crop and bare. On T13's numbers bare passes on Europe (0.70) and pooled (0.69) and fails on Africa (0.17) and North America (0.53): no class passes M3. R1–R7 and the thresholds are not touched.
