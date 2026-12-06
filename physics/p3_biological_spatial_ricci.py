#!/usr/bin/env python3
"""P3: Real human spatial transcriptomics D2 energy bound & Discrete Balanced Forman Curvature bridge.

Cross-repository Tier X consistency study bridging `triangular-universal-optimality-lean`
(D1-D4 Riesz/Gaussian universal optimality bounds, Voronoi density estimator P2) and
`SocrateAI-Scientific-OrganonBiosymbolicum` (Discrete Balanced Forman Curvature, Topping et al.
ICLR 2022, and |psi6| hexatic order on 2D tissue geometries).

Public data (downloaded live with SHA-256 verification, zero clinical claims):
  1. NCBI GEO GSE144239 / GSM4565823_P4_rep1_tissue_positions_list.csv.gz (10x Visium hexagonal A2)
  2. NCBI GEO GSE144239 / GSM4565825_P6_rep1_tissue_positions_list.csv.gz (10x Visium hexagonal A2)
  3. almaan/her2st@85df7411b987a7dec3feff9718b869a7a82091ec H1_selection.tsv (100um ST square Z2)

Usage:
  PYTHONHASHSEED=0 python3 physics/p3_biological_spatial_ricci.py [--out physics/results] [--cache physics/data]
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import math
import urllib.request
from dataclasses import dataclass
from pathlib import Path
from typing import Callable

import mpmath
import numpy as np
from scipy.spatial import Delaunay, Voronoi, cKDTree
from scipy.stats import spearmanr

SOURCES = {
    "CSCC_P4_VIS": {
        "url": "https://ftp.ncbi.nlm.nih.gov/geo/samples/GSM4565nnn/GSM4565823/suppl/GSM4565823_P4_rep1_tissue_positions_list.csv.gz",
        "expected_sha256": "253d6f21ad6cbb79",
        "kind": "visium_csv_gz",
        "rc": 6.0,
    },
    "CSCC_P6_VIS": {
        "url": "https://ftp.ncbi.nlm.nih.gov/geo/samples/GSM4565nnn/GSM4565825/suppl/GSM4565825_P6_rep1_tissue_positions_list.csv.gz",
        "expected_sha256": "a6686011a4424d91",
        "kind": "visium_csv_gz",
        "rc": 6.0,
    },
    "HER2_H1_ST": {
        "url": "https://raw.githubusercontent.com/almaan/her2st/85df7411b987a7dec3feff9718b869a7a82091ec/data/ST-spotfiles/H1_selection.tsv",
        "expected_sha256": "fc9cc5bad3a1e26e",
        "kind": "her2st_tsv",
        "rc": 4.0,
    },
}

N_CONTROL_SEEDS = 20
JITTERS = (0.05, 0.10, 0.20)
MISMATCH = 1.3
N_PERM_RICCI = 200
C_TRI = math.sqrt(2.0 / math.sqrt(3.0))
B1 = np.array([C_TRI, 0.0])
B2 = np.array([C_TRI / 2.0, C_TRI * math.sqrt(3.0) / 2.0])


@dataclass(frozen=True)
class Potential:
    name: str
    g: Callable[[np.ndarray], np.ndarray]
    s: float | None

    def tail(self, rc: float) -> float:
        if self.s is None:
            return 0.0
        return 2.0 * math.pi * (rc ** (2.0 - self.s)) / (self.s - 2.0)


def make_potentials() -> list[Potential]:
    out = [Potential(f"gauss_a{a:g}", (lambda t, a=a: np.exp(-math.pi * a * t)), None) for a in (0.5, 1, 2, 4)]
    out += [Potential(f"riesz_s{s}", (lambda t, s=s: t ** (-s / 2.0)), float(s)) for s in (3, 4, 6)]
    return out


def lattice_points(radius: float) -> np.ndarray:
    k = int(radius / (C_TRI * math.sqrt(3.0) / 2.0)) + 2
    j, i = np.meshgrid(np.arange(-k, k + 1), np.arange(-k, k + 1))
    pts = i.reshape(-1, 1) * B1 + j.reshape(-1, 1) * B2
    return pts[np.linalg.norm(pts, axis=1) <= radius]


def riesz_lattice_closed_form(s: float) -> float:
    sig = mpmath.mpf(s) / 2
    l_chi = mpmath.power(3, -sig) * (mpmath.zeta(sig, mpmath.mpf(1) / 3) - mpmath.zeta(sig, mpmath.mpf(2) / 3))
    return float(mpmath.power(2 / mpmath.sqrt(3), -sig) * 6 * mpmath.zeta(sig) * l_chi)


def lattice_energy(p: Potential, density: float = 1.0) -> tuple[float, float]:
    pts = lattice_points(60.0)
    t = np.sum(pts ** 2, axis=1)
    t = t[t > 1e-12] / density
    direct = float(np.sum(p.g(t)))
    if p.s is None:
        return direct, direct
    scale = density ** (p.s / 2.0)
    closed = riesz_lattice_closed_form(p.s) * scale
    return closed, direct + scale * 2.0 * math.pi * (60.0 ** (2.0 - p.s)) / (p.s - 2.0)


def polygon_area(v: np.ndarray) -> float:
    x, y = v[:, 0], v[:, 1]
    return 0.5 * abs(float(np.dot(x, np.roll(y, -1)) - np.dot(y, np.roll(x, -1))))


def inner_mask(pts: np.ndarray, lo: np.ndarray, hi: np.ndarray, margin: float) -> np.ndarray:
    return np.all((pts >= lo + margin) & (pts <= hi - margin), axis=1)


def voronoi_density(raw: np.ndarray, inner: np.ndarray) -> float:
    vor = Voronoi(raw)
    total = 0.0
    used = 0
    for i in np.flatnonzero(inner):
        reg = vor.regions[vor.point_region[i]]
        if not reg or -1 in reg:
            continue
        total += polygon_area(vor.vertices[reg])
        used += 1
    if used == 0 or total <= 0.0:
        raise ValueError("No bounded Voronoi cells for inner points")
    return float(used / total)


def to_density_one(raw: np.ndarray, rc: float) -> tuple[np.ndarray, float]:
    lo, hi = raw.min(0), raw.max(0)
    rho = len(raw) / max(float(np.prod(hi - lo)), 1e-12)
    for _ in range(2):
        m = rc / math.sqrt(rho)
        inner = inner_mask(raw, lo, hi, m)
        if int(inner.sum()) < 10:
            m = 0.25 * float(np.min(hi - lo))
            inner = inner_mask(raw, lo, hi, m)
        rho = voronoi_density(raw, inner)
    return raw * math.sqrt(rho), rho


def per_point_energies(pts: np.ndarray, pots: list[Potential], rc: float) -> tuple[np.ndarray, dict[str, np.ndarray]]:
    lo, hi = pts.min(0), pts.max(0)
    inner = np.flatnonzero(inner_mask(pts, lo, hi, rc))
    tree = cKDTree(pts)
    nbrs = tree.query_ball_point(pts[inner], rc)
    out = {p.name: np.empty(len(inner)) for p in pots}
    for row, (i, nb) in enumerate(zip(inner, nbrs)):
        nb = np.asarray([j for j in nb if j != i])
        t = np.sum((pts[nb] - pts[i]) ** 2, axis=1)
        for p in pots:
            out[p.name][row] = float(np.sum(p.g(t))) + p.tail(rc)
    return inner, out


def compute_gaps(pts_raw: np.ndarray, pots: list[Potential], rc: float, density_factor: float = 1.0) -> dict[str, float]:
    pts, _ = to_density_one(pts_raw, rc)
    _, e = per_point_energies(pts, pots, rc)
    res = {}
    for p in pots:
        lat, _ = lattice_energy(p, density_factor)
        res[p.name] = (float(e[p.name].mean()) - lat) / lat
    return res


def patch(kind: str, n: int, aspect: float, rng: np.random.Generator, jitter: float = 0.0) -> np.ndarray:
    w, h = math.sqrt(n * aspect), math.sqrt(n / aspect)
    r = math.hypot(w, h) / 2.0 + 3.0
    if kind == "tri":
        base = lattice_points(r)
    else:
        k = int(r) + 2
        g = np.arange(-k, k + 1, dtype=float)
        base = np.stack(np.meshgrid(g, g), -1).reshape(-1, 2)
    th = float(rng.uniform(0.0, 2.0 * math.pi))
    rot = np.array([[math.cos(th), -math.sin(th)], [math.sin(th), math.cos(th)]])
    pts = base @ rot.T + rng.uniform(-1.0, 1.0, 2)
    pts = pts[(np.abs(pts[:, 0]) <= w / 2.0) & (np.abs(pts[:, 1]) <= h / 2.0)]
    if jitter > 0.0:
        pts = pts + rng.normal(0.0, jitter, pts.shape)
    return pts


# ---------------------------------------------------------------- Discrete Balanced Forman & |psi6|
def delaunay_ricci_and_psi6(pts: np.ndarray) -> dict[str, object]:
    """Compute interior Delaunay Balanced Forman curvature (Topping ICLR 2022) & |psi6|."""
    n = len(pts)
    tri = Delaunay(pts)
    adj: dict[int, set[int]] = {i: set() for i in range(n)}
    hull_nodes: set[int] = set(int(x) for x in tri.convex_hull.ravel())
    for simp in tri.simplices:
        a, b, c = int(simp[0]), int(simp[1]), int(simp[2])
        for u, v in ((a, b), (b, c), (a, c)):
            adj[u].add(v)
            adj[v].add(u)
    margin: set[int] = set(hull_nodes)
    for h in hull_nodes:
        margin.update(adj[h])
    interior = np.array([i for i in range(n) if i not in margin], dtype=int)

    edges = sorted((u, v) for u in range(n) for v in adj[u] if u < v)
    bf_edge: dict[tuple[int, int], float] = {}
    for i, j in edges:
        ni, nj = adj[i], adj[j]
        di, dj = len(ni), len(nj)
        dmin, dmax = min(di, dj), max(di, dj)
        if dmin <= 1:
            bf_edge[(i, j)] = 0.0
            continue
        common = ni.intersection(nj)
        t_cnt = len(common)
        si = ni - common - {j}
        sj = nj - common - {i}
        s4i: dict[int, int] = {}
        s4j: dict[int, int] = {}
        for k in si:
            hits = adj[k].intersection(sj)
            if hits:
                s4i[k] = len(hits)
                for w in hits:
                    s4j[w] = s4j.get(w, 0) + 1
        base = 2.0 / di + 2.0 / dj - 2.0 + 2.0 * t_cnt / dmax + t_cnt / dmin
        if s4i or s4j:
            gmax = max(max(s4i.values(), default=0), max(s4j.values(), default=0))
            sq = (len(s4i) + len(s4j)) / float(gmax)
        else:
            sq = 0.0
        bf_edge[(i, j)] = float(base + sq)

    # Vertex-averaged Balanced Forman curvature & |psi6| over interior vertices
    tree = cKDTree(pts)
    v_bf = np.empty(len(interior), dtype=float)
    v_psi6 = np.empty(len(interior), dtype=float)
    v_deg = np.empty(len(interior), dtype=int)
    for idx_pos, u in enumerate(interior):
        nbrs = adj[int(u)]
        v_deg[idx_pos] = len(nbrs)
        v_bf[idx_pos] = float(np.mean([bf_edge[(min(int(u), v), max(int(u), v))] for v in nbrs]))
        _, nn_idx = tree.query(pts[int(u)], k=7)
        nn6 = nn_idx[1:7]
        ang = np.arctan2(pts[nn6, 1] - pts[int(u), 1], pts[nn6, 0] - pts[int(u), 0])
        v_psi6[idx_pos] = float(np.abs(np.mean(np.exp(6j * ang))))

    return {
        "interior_idx": interior,
        "v_bf": v_bf,
        "v_psi6": v_psi6,
        "v_deg": v_deg,
        "mean_bf": float(np.mean(v_bf)),
        "mean_psi6": float(np.mean(v_psi6)),
        "defect_57_frac": float(np.mean(v_deg != 6)),
    }


def perm_spearman(x: np.ndarray, y: np.ndarray, rng: np.random.Generator, n_perm: int = N_PERM_RICCI) -> dict[str, float]:
    rho_obs = float(spearmanr(x, y).statistic)
    if not math.isfinite(rho_obs):
        return {"rho": 0.0, "perm_p_200": 1.0}
    ge = 0
    for _ in range(n_perm):
        yp = rng.permutation(y)
        r = float(spearmanr(x, yp).statistic)
        if math.isfinite(r) and abs(r) >= abs(rho_obs) - 1e-15:
            ge += 1
    return {"rho": rho_obs, "perm_p_200": float((1 + ge) / (n_perm + 1))}


# ---------------------------------------------------------------- data fetching
def fetch_sources(cache: Path) -> tuple[dict[str, dict[str, np.ndarray]], dict[str, dict[str, str]]]:
    cache.mkdir(parents=True, exist_ok=True)
    datasets: dict[str, dict[str, np.ndarray]] = {}
    provenance: dict[str, dict[str, str]] = {}

    for name, cfg in SOURCES.items():
        fpath = cache / f"p3_{name}.dat"
        if not fpath.exists():
            req = urllib.request.Request(cfg["url"], headers={"User-Agent": "Python-urllib/3.11"})
            fpath.write_bytes(urllib.request.urlopen(req, timeout=30).read())
        raw = fpath.read_bytes()
        sha = hashlib.sha256(raw).hexdigest()
        if not sha.startswith(cfg["expected_sha256"]):
            raise SystemExit(f"SHA-256 prefix mismatch for {name}: got {sha[:16]}, expected {cfg['expected_sha256']}")
        provenance[name] = {
            "url": cfg["url"],
            "sha256": sha,
            "bytes": str(len(raw)),
            "checksum_verified": "yes",
        }
        txt = gzip.decompress(raw).decode() if cfg["kind"] == "visium_csv_gz" else raw.decode()
        lines = [ln for ln in txt.strip().splitlines() if ln.strip()]
        if cfg["kind"] == "visium_csv_gz":
            all_xy, in_xy = [], []
            for ln in lines:
                parts = ln.split(",")
                in_tis = int(parts[1])
                px, py = float(parts[4]), float(parts[5])
                all_xy.append((px, py))
                if in_tis == 1:
                    in_xy.append((px, py))
            datasets[name] = {
                "full_array": np.array(all_xy, dtype=float),
                "in_tissue": np.array(in_xy, dtype=float),
            }
        else:
            xy = []
            for ln in lines[1:]:
                parts = ln.split("\t")
                xy.append((float(parts[4]), float(parts[5])))
            datasets[name] = {"in_tissue": np.array(xy, dtype=float)}
    return datasets, provenance


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=Path("physics/results"))
    ap.add_argument("--cache", type=Path, default=Path("physics/data"))
    ap.add_argument("--seed", type=int, default=20261206)
    args = ap.parse_args()

    pots = make_potentials()
    rng = np.random.default_rng(args.seed)
    lattice = {}
    for p in pots:
        v, x = lattice_energy(p)
        lattice[p.name] = {"value": v, "cross_check": x, "rel_diff": abs(v - x) / v}

    datasets, prov = fetch_sources(args.cache)
    report: dict[str, object] = {
        "id": "P3",
        "tier": "X (exploratory biological spatial consistency + Discrete Ricci bridge; zero clinical claims)",
        "seed": args.seed,
        "provenance": prov,
        "lattice_energy_density1": lattice,
        "real_spatial_checks": {},
        "ricci_disorder_bridge": {},
    }
    problems: list[str] = []

    # 1. Evaluate D2 bound + C1-C4 controls on real human spatial configurations
    eval_cases = [
        ("CSCC_P4_VIS_full_hex_array", datasets["CSCC_P4_VIS"]["full_array"], 6.0, "hexagonal_A2"),
        ("CSCC_P6_VIS_full_hex_array", datasets["CSCC_P6_VIS"]["full_array"], 6.0, "hexagonal_A2"),
        ("HER2_H1_ST_square_tissue", datasets["HER2_H1_ST"]["in_tissue"], 4.0, "square_Z2"),
    ]
    for cname, xy, rc, geom in eval_cases:
        n = len(xy)
        aspect = float(np.ptp(xy[:, 0]) / max(np.ptp(xy[:, 1]), 1e-12))
        c1 = [compute_gaps(patch("tri", n, aspect, rng), pots, rc) for _ in range(N_CONTROL_SEEDS)]
        c1_max_p = {p.name: max(abs(r[p.name]) for r in c1) for p in pots}
        tol_p = {k: 3.0 * v for k, v in c1_max_p.items()}
        c2 = {str(sig): compute_gaps(patch("tri", n, aspect, rng, jitter=sig), pots, rc) for sig in JITTERS}
        c3 = compute_gaps(patch("sq", n, aspect, rng), pots, rc)
        real = compute_gaps(xy, pots, rc)
        c4 = compute_gaps(xy, pots, rc, density_factor=MISMATCH)

        for p in pots:
            tol = tol_p[p.name]
            if real[p.name] < -tol:
                problems.append(f"{cname} {p.name}: data gap {real[p.name]:.3e} < -tol {-tol:.3e}")
        if not any(c4[p.name] < -tol_p[p.name] for p in pots):
            problems.append(f"{cname}: C4 density mismatch never violated bound")

        pts_d1, rho_hat = to_density_one(xy, rc)
        ric = delaunay_ricci_and_psi6(pts_d1)
        report["real_spatial_checks"][cname] = {
            "geometry_expected": geom,
            "n_spots": n,
            "rc": rc,
            "rho_hat": rho_hat,
            "tol_per_potential": tol_p,
            "data_gap": real,
            "C2_jitter_gaps": c2,
            "C3_square_gap": c3,
            "C4_mismatch_gap": c4,
            "mean_balanced_forman_interior": ric["mean_bf"],
            "mean_abs_psi6_interior": ric["mean_psi6"],
            "delaunay_57_defect_frac_interior": ric["defect_57_frac"],
        }

    # 2. Pre-registered Organon Biosymbolicum Discrete Ricci Bridge on real CSCC_P4_VIS in-tissue mask
    #    under progressive biological packing disorder (sigma in {0.05, 0.10, 0.20} in density-1 units)
    in_pts_raw = datasets["CSCC_P4_VIS"]["in_tissue"]
    in_pts_d1, _ = to_density_one(in_pts_raw, 6.0)
    lat_g1 = lattice["gauss_a1"]["value"]
    lat_r4 = lattice["riesz_s4"]["value"]
    for sig in JITTERS:
        pert = in_pts_d1 + rng.normal(0.0, sig, size=in_pts_d1.shape)
        ric = delaunay_ricci_and_psi6(pert)
        inner_e, e_dict = per_point_energies(pert, [pots[1], pots[5]], 6.0)  # gauss_a1, riesz_s4
        # Intersect interior Ricci nodes with inner energy nodes
        e_map = {int(idx): pos for pos, idx in enumerate(inner_e)}
        bf_sel, psi6_sel, eg1_sel, er4_sel = [], [], [], []
        for pos_r, u in enumerate(ric["interior_idx"]):
            if int(u) in e_map:
                ep = e_map[int(u)]
                bf_sel.append(ric["v_bf"][pos_r])
                psi6_sel.append(ric["v_psi6"][pos_r])
                eg1_sel.append(e_dict["gauss_a1"][ep] - lat_g1)
                er4_sel.append(e_dict["riesz_s4"][ep] - lat_r4)
        bf_a = np.array(bf_sel)
        psi6_a = np.array(psi6_sel)
        eg1_a = np.array(eg1_sel)
        er4_a = np.array(er4_sel)
        c_bf_psi6 = perm_spearman(bf_a, psi6_a, rng)
        c_bf_g1 = perm_spearman(bf_a, eg1_a, rng)
        c_bf_r4 = perm_spearman(bf_a, er4_a, rng)
        c_psi6_r4 = perm_spearman(psi6_a, er4_a, rng)
        report["ricci_disorder_bridge"][f"CSCC_P4_in_tissue_jitter_{sig:.2f}"] = {
            "n_matched_interior_spots": int(len(bf_a)),
            "mean_balanced_forman": float(np.mean(bf_a)),
            "mean_abs_psi6": float(np.mean(psi6_a)),
            "defect_57_frac": ric["defect_57_frac"],
            "spearman_bf_vs_psi6": c_bf_psi6,
            "spearman_bf_vs_gauss_a1_excess": c_bf_g1,
            "spearman_bf_vs_riesz_s4_excess": c_bf_r4,
            "spearman_psi6_vs_riesz_s4_excess": c_psi6_r4,
        }

    report["gate"] = "PASS" if not problems else "FAIL"
    report["problems"] = problems

    args.out.mkdir(parents=True, exist_ok=True)
    out_json = args.out / "P3_biological_spatial_ricci.json"
    out_json.write_text(json.dumps(report, indent=2) + "\n")
    print(f"P3 GATE: {report['gate']} (problems={len(problems)}) -> {out_json}")
    for k, v in report["real_spatial_checks"].items():
        print(f"  [{k}] n={v['n_spots']} riesz_s4_gap={v['data_gap']['riesz_s4']:+.4f} gauss_a1_gap={v['data_gap']['gauss_a1']:+.4f} |psi6|={v['mean_abs_psi6_interior']:.4f} BF={v['mean_balanced_forman_interior']:+.4f} 5-7={v['delaunay_57_defect_frac_interior']:.3f}")
    for k, v in report["ricci_disorder_bridge"].items():
        print(f"  [{k}] n={v['n_matched_interior_spots']} 5-7={v['defect_57_frac']:.3f} |psi6|={v['mean_abs_psi6']:.3f} BF={v['mean_balanced_forman']:+.3f} | rho(BF,psi6)={v['spearman_bf_vs_psi6']['rho']:+.3f} (p={v['spearman_bf_vs_psi6']['perm_p_200']:.4f}) | rho(BF,Riesz4)={v['spearman_bf_vs_riesz_s4_excess']['rho']:+.3f} (p={v['spearman_bf_vs_riesz_s4_excess']['perm_p_200']:.4f})")
    return 0 if not problems else 1


if __name__ == "__main__":
    raise SystemExit(main())
