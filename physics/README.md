# Physical use case P1: the D2 energy bound against measured skyrmion lattices

**Tier X (consistency evidence). This is not a validation of the upstream proof. Headline: P2, gate PASS.**

## Data

The data are two Kerr-microscopy snapshots of a 2D skyrmion lattice in a thin-film multilayer:

| Snapshot | Skyrmions | Mean spacing |
|---|---|---|
| 330 K, 40 µT | 1,619 | 9.2 µm |
| 338 K, 20 µT | 4,225 | 5.7 µm |

Each file gives positions in µm and the measured local order |ψ₆|. Source:

- *Data for the article "Skyrmion Lattice Phases in Thin Film Multilayer"*, Zenodo,
  doi:[10.5281/zenodo.4450305](https://doi.org/10.5281/zenodo.4450305), licence CC-BY-4.0.
- Files used: `fig3/FIG_snap_absPsi6_330K_40uT.dat` and `fig3/FIG_snap_absPsi6_338K_20uT.dat`.
- Article: [arXiv:2004.09244](https://arxiv.org/abs/2004.09244). All credit for the measurements goes to its authors.
- The script downloads the archive from Zenodo and checks its md5 against the Zenodo API before using it. The data are
  not redistributed here.

## What is tested

The test rests on D2 together with upstream's `universal_energy_minimum`:

> For every completely monotone potential g of the squared distance, and every configuration of density ρ, the energy
> per point is at least that of the triangular lattice at density ρ.

The bound holds for *any* configuration and *any* such g. So a measured point pattern is a valid input, whatever the
skyrmions' true interaction. We test seven potentials:

- short-range Gaussians e^{−παt} with α ∈ {0.5, 1, 2, 4} (density-1 units);
- Riesz t^{−s/2} with s ∈ {3, 4, 6}, which is informative for s > 2 (D1b).

A finite window is only a proxy for the theorem's liminf over growing disks. The estimator (density from an inner box,
cutoff R_c = 6) and the controls C1–C4 were fixed in [`prereg/P1_skyrmion.json`](../prereg/P1_skyrmion.json) before the
data were analysed.

## Results

[`results/P2_skyrmion.md`](results/P2_skyrmion.md) is the headline. Earlier runs are kept unchanged:
[`results/P1_skyrmion.md`](results/P1_skyrmion.md) (as preregistered) and [`results/P1b_skyrmion.md`](results/P1b_skyrmion.md)
(post-hoc amendment).

| | P1 (as preregistered) | P1b (post-hoc amendment) | **P2 (new preregistration)** |
|---|---|---|---|
| Density estimator | point count in an inner box | point count in an inner box | **Voronoi cells of the averaged points** |
| Tolerance | one value across potentials (0.25–0.31) | per potential (3–39%) | per potential (1e-14 for Gaussians; 1e-4 to 1.2e-2 for Riesz) |
| Data below the bound | none | none | **none** |
| Gate | FAIL (controls) | FAIL (8 of 14 pairs unresolved) | **PASS (all 14 pairs resolved)** |

**Why P1 and P1b failed.** Counting points in a box gave a perfect lattice an apparent energy error of 3–10%. That
is more than the 1–4% square-vs-triangle difference for soft potentials, so those potentials could not be resolved.

**Why P2 resolves them.** The Voronoi estimator gives every cell of a perfect lattice an area of exactly 1/ρ. That
drops the calibration error to rounding level for Gaussians. For Riesz the remaining error is the R_c = 6 tail
approximation.

The controls in P2 behave as theory predicts:

- **Square lattice:** for Riesz s = 4 it sits +4.18–4.20% above the triangular lattice; the closed forms give 4.21%.
  For the Gaussian with α = 0.5 it sits +0.643% above; the theta-function value is about 0.65%.
- **Jittered lattices:** every jitter series increases with σ.
- **Density mismatch:** evaluating the data against the lattice at 1.3 ρ̂ violates the bound, so the test can fail.

**Outcome (Tier X).** Both measured skyrmion configurations lie above the triangular-lattice bound for all seven
completely monotone potentials, and every gap exceeds its tolerance:

- 330 K: +4.2% (Gaussian α = 0.5), +4.3% (Riesz s = 3), +10.6% (s = 4), +32% (s = 6);
- 338 K: +3.0%, +2.7%, +6.5% and +19% for the same four potentials.

The very large α = 2 and α = 4 gaps mostly measure the scatter of nearest-neighbour spacings. The colder, lower-field
330 K snapshot sits further above the bound than the 338 K one for every potential.

**Exploratory, not gated.** The local energy excess correlates with the measured |ψ₆| at −0.057 (p = 0.002) at 338 K,
the expected sign. At 330 K the correlation is +0.037 (p = 0.30), the opposite sign and not significant.

**Honesty notes.**
- P2 was designed after P1 and P1b were seen. Its data verdict was therefore not blind, because every data gap was
  already positive. What P2 had to pass were its controls, and it did.
- No estimator was changed after the P2 run.

## What this does not show

- It does not test the upstream proof or its statement fidelity (red-team target T1).
- It does not show that skyrmions interact through a completely monotone potential.
- It cannot separate the global theorem from results that were already known. These configurations are perturbed
  triangular lattices, and lattice-only optimality plus local optimality
  ([arXiv:2511.03353](https://arxiv.org/abs/2511.03353)) already predict that they sit above the lattice.

## Use it on your own data

`ubound.py` packages the P2 estimator and its controls for any 2D point file. Every potential gets one of four
verdicts: *above the bound (resolved)*, *at the bound within tolerance*, *unresolved* (the controls failed, so the
number means nothing) or *below the bound*.

```bash
python3 physics/ubound.py --self-test        # perfect lattice at the bound; square above; wrong density below
python3 physics/ubound.py positions.csv --cols 0,1 --potentials gauss:1,riesz:3,riesz:6,yukawa:1 --json out.json
```

Yukawa (`yukawa:K`) is labelled Tier C, because its complete monotonicity is a written argument and not
kernel-checked. On the skyrmion snapshots it resolves κ = 1 and 2 (+1.5% to +5.5%) and reports κ = 0.5 as
unresolved. See `results/ubound_*.json` and the
[physicist guide](../docs/physicist_guide/guide.pdf).

## Reproduce

```bash
python3 physics/skyrmion_check.py                                              # P1, as preregistered
python3 physics/skyrmion_check.py --tol-mode per-potential --seed 20261012 --tag P1b
python3 physics/skyrmion_check.py --tol-mode per-potential --seed 20261013 --density voronoi --tag P2   # headline
PYTHONHASHSEED=0 python3 physics/p3_biological_spatial_ricci.py                # P3: human spatial arrays + Ricci bridge
```

## Physical use case P3: human spatial transcriptomics arrays & Discrete Balanced Forman bridge (Tier X)

**Status: Tier X exploratory consistency check (`gate: PASS`, `0` problems, zero clinical claims).** Preregistered in [`prereg/P3_biological_spatial_ricci.json`](../prereg/P3_biological_spatial_ricci.json), code in [`physics/p3_biological_spatial_ricci.py`](p3_biological_spatial_ricci.py), output in [`physics/results/P3_biological_spatial_ricci.json`](results/P3_biological_spatial_ricci.json).

- **Real public human spatial transcriptomics coordinates (SHA-256 verified live):**
  - `CSCC_P4_VIS` & `CSCC_P6_VIS` (NCBI GEO `GSE144239` / `GSM4565823` & `GSM4565825`, 10x Visium hexagonal $A_2$ capture array, `n = 4,992` spots each): `gauss_a1_gap = +0.0000`, `riesz_s4_gap = +0.0011`, interior $|\psi_6| = 0.9826 / 0.9814$, interior 5–7 defects `2.7% / 3.0%` — respecting the `D2` bound across all 7 potentials and all `C1`–`C4` controls.
  - `HER2_H1_ST` (`Zenodo 4751624` / `almaan/her2st@85df7411`, `100 µm` square $\mathbb{Z}^2$ ST tissue slice, `n = 613` spots): `riesz_s4_gap = +0.0631` (`+6.31%`), `gauss_a1_gap = +0.1923`, interior $|\psi_6| = 0.1123$ — strictly above the $A_2$ bound (exceeding the `+4.21%` infinite square-lattice gap due to real irregular tissue boundaries).
- **Honest negative/opposite-sign finding on the planar Delaunay Balanced Forman bridge (`CSCC_P4_VIS` in-tissue mask under jitter $\sigma \in \{0.05, 0.10, 0.20\}$, `200` permutations):**
  - Because every interior edge of a planar Delaunay triangulation shares exactly `t = 2` triangles (zero 4-cycles), a regular degree-6 $A_2$ lattice sits at exact `BF = 2/6 + 2/6 - 2 + 4/6 + 2/6 = -1/3 ≈ -0.3333`. Increasing disorder introduces degree-5 and degree-4 vertices (`BF > -1/3`) that lift vertex-averaged `BF` (`-0.306 → -0.239 → -0.035`) and produce a **positive** Spearman correlation with local Riesz `s = 4` excess (`ρ = +0.214`, `perm_p_200 = 0.0050` at $\sigma = 0.20$) — the **opposite** sign of the naive pre-registered expectation!
  - **Lesson learned:** On planar Delaunay triangulations, discrete Gauss–Bonnet curvature $\propto (6 - d_i)$ separates degree-5 (positive excess) from degree-7 (negative excess) disclinations, whereas non-planar kNN / expression-weighted biological graphs are required for Balanced Forman / Ollivier-Ricci to detect triangle-poor ($t = 0$) compartment bottlenecks.

This needs numpy, scipy and mpmath, and takes about 20 s.

## Possible next steps

- Use more snapshots across the paper's temperature and field series (only the two `fig3` snapshots are position data
  in this record).
- Try a system whose interaction is known to be completely monotone, such as dipolar colloids (1/r³, which is Riesz
  s = 3), so the energy gap has a direct physical meaning.
