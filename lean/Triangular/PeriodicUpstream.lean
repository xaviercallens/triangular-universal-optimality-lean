import Triangular.PeriodicDeficit
import OAI.Analysis.Triangular.Energy.Universal
import OAI.Analysis.Triangular.Schwartz.GaussianPair

/-!
# D8 G5b: replacing the verbatim `Up*` copies by the real upstream modules

This file imports the **real** upstream modules (`OAI.Analysis.Triangular.Energy.Basic` through
`Energy.Universal`, and `Schwartz.GaussianPair`), prebuilt in `openai-math-src/build`.

(1) **Definitional equalities.** Our verbatim copies (`PeriodicDensity`, `PeriodicEnergyBridge`) coincide with
upstream by `rfl` / `Iff.rfl`: `UpDiskPoints = diskPoints`, `UpDiskCount = diskCount`,
`UpDensityOne ↔ DensityOne`, `UpLocallyFinite ↔ LocallyFinite`, `UpDiskEnergy = diskEnergy`, `UpEnergy = energy`,
`UpGaussPot = OAI.AtomicTriangular.gaussPot = OAI.TriangularUniversal.gaussPot`. Both `Plane`s are the
abbreviation `EuclideanSpace ℝ (Fin 2)`; both sides use `open Classical` for the `dite` in `diskPoints`.
Also `OAI.AtomicTriangular.A = OAI.TriangularUniversal.triangularLattice` (upstream's `A_eq_support`).

(2) **Restatements with upstream names**: `ofZLattice_densityOne`, `periodic_locallyFinite`,
`energy_gaussPot_ofZLattice`, `periodic_unique_single_gaussian_energy`, `periodic_minSep_eq_of_energy`.

(3) **The actual minorant from upstream.** For every `α > 0` (upstream's `gaussianPair α hα`, defined by cases
`1 ≤ α` / reciprocal, `Schwartz/GaussianPair.lean:111-113`) `fAlpha α hα := (gaussianPair α hα).first`, a radial
Schwartz function. Proved here:
* `fAlpha_minorant`: the `Minorant` hypothesis of `PeriodicDeficit` holds for `fAlpha α hα` (everywhere, not
  only off `0`);
* `fAlpha_contact_A`: `fAlpha = G_α` on every nonzero displacement of `A` (so all deficit terms of `A` vanish);
* `EA_eq_sharp_value`: `E(A) = f̂_α(0) - f_α(0)` (paper eq. (10)), from upstream's `sharp_value`,
  `gaussianPair_poisson` and `lattice_energy_eq`, through our G4 bridge;
* `periodic_unique_single_gaussian_fAlpha`: the single-Gaussian uniqueness with `f := fAlpha`, the minorant
  hypothesis discharged.

**Remaining [Tier L] hypotheses (not proved here)**: `DeficitIdentity` (paper eq. (14); it needs Poisson summation
on a shifted rank-2 `ℤ`-lattice, absent from Mathlib and upstream: deferred, see `docs/TODO_POISSON.md`),
`FirstShellStrict` (paper Lemma 4.2), `0 ≤ T`, summability of the deficit terms, and `h_pack` (Thue / Fejes Tóth).
No custom axiom, no `sorry`.
-/

namespace TriangularPeriodic

open Filter Topology Real Set
open scoped ENNReal

set_option linter.unusedSectionVars false

/-! ## (1) Definitional equalities with upstream -/

section Defeq

theorem upPlane_eq : OAI.TriangularUniversal.Plane = Plane := rfl

theorem upDiskPoints_eq_diskPoints (C : Set Plane) (R : ℝ) :
    UpDiskPoints C R = OAI.TriangularUniversal.diskPoints C R := rfl

theorem upDiskCount_eq_diskCount (C : Set Plane) (R : ℝ) :
    UpDiskCount C R = OAI.TriangularUniversal.diskCount C R := rfl

theorem upDensityOne_iff (C : Set Plane) : UpDensityOne C ↔ OAI.TriangularUniversal.DensityOne C := Iff.rfl

theorem upLocallyFinite_iff (C : Set Plane) :
    UpLocallyFinite C ↔ OAI.TriangularUniversal.LocallyFinite C := Iff.rfl

theorem upDiskEnergy_eq_diskEnergy (g : ℝ → ℝ) (C : Set Plane) (R : ℝ) :
    UpDiskEnergy g C R = OAI.TriangularUniversal.diskEnergy g C R := rfl

theorem upEnergy_eq_energy (g : ℝ → ℝ) (C : Set Plane) :
    UpEnergy g C = OAI.TriangularUniversal.energy g C := rfl

theorem upGaussPot_eq (α : ℝ) : UpGaussPot α = OAI.AtomicTriangular.gaussPot α := rfl

theorem upGaussPot_eq' (α : ℝ) : UpGaussPot α = OAI.TriangularUniversal.gaussPot α := rfl

/-- `gaussW` of `PeriodicDeficit` is upstream's `gaussian`. -/
theorem gaussW_eq_gaussian (α : ℝ) : gaussW α = OAI.AtomicTriangular.gaussian α := rfl

/-- Upstream's two names for the triangular lattice agree (upstream lemma `A_eq_support`). -/
theorem A_eq_triangularLattice : OAI.AtomicTriangular.A = OAI.TriangularUniversal.triangularLattice :=
  OAI.AtomicTriangular.A_eq_support

end Defeq

/-! ## (2) Restatements with the real upstream names -/

section Restate

/-- Periodic carriers of covolume `n` with `n` distinct cosets satisfy upstream's `DensityOne`. -/
theorem ofZLattice_densityOne {n : ℕ} (L : Submodule ℤ Plane) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : Fin n → Plane) (hv : ∀ i j, v i - v j ∈ L → i = j) (hcov : ZLattice.covolume L = n) :
    OAI.TriangularUniversal.DensityOne (ofZLattice L v hv).carrier :=
  ofZLattice_upDensityOne L v hv hcov

/-- Every periodic carrier satisfies upstream's `LocallyFinite`. -/
theorem periodic_locallyFinite {n : ℕ} (P : PeriodicConfig n) :
    OAI.TriangularUniversal.LocallyFinite P.carrier :=
  periodic_upLocallyFinite P

/-- **G4 bridge, upstream names.** Upstream `energy (gaussPot α)` of a periodic carrier is the normalised coset
sum, for every `α > 0`. -/
theorem energy_gaussPot_ofZLattice {n : ℕ} (L : Submodule ℤ Plane) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : Fin n → Plane) (hv : ∀ i j, v i - v j ∈ L → i = j) (hcov : ZLattice.covolume L = n)
    {α : ℝ} (hα : 0 < α) :
    OAI.TriangularUniversal.energy (OAI.AtomicTriangular.gaussPot α) (ofZLattice L v hv).carrier =
      ENNReal.ofReal ((1 / (n : ℝ)) * ∑' p : PairIdx L v, Real.exp (-π * α * (pairDist L v p) ^ 2)) :=
  upEnergy_gauss_eq L v hv hcov hα

/-- `periodic_minSep_eq_of_upEnergy` with upstream's `energy`, `gaussPot` and `A`. -/
theorem periodic_minSep_eq_of_energy {n : ℕ} [NeZero n] (L : Submodule ℤ Plane) [DiscreteTopology L]
    [IsZLattice ℝ L] (v : Fin n → Plane) (hv : ∀ i j, v i - v j ∈ L → i = j)
    (hcov : ZLattice.covolume L = n) (a : ℕ → ℝ) (ha : Tendsto a atTop atTop) (ha1 : ∀ k, 1 ≤ a k)
    (hE : ∀ k, OAI.TriangularUniversal.energy (OAI.AtomicTriangular.gaussPot (a k)) (ofZLattice L v hv).carrier =
      OAI.TriangularUniversal.energy (OAI.AtomicTriangular.gaussPot (a k)) OAI.AtomicTriangular.A) :
    ∃ r : ℝ, 0 < r ∧ (∀ p : PairIdx L v, r ≤ pairDist L v p) ∧ (∃ p, pairDist L v p = r) ∧
      r = triMinDist :=
  periodic_minSep_eq_of_upEnergy L v hv hcov a ha ha1 hE

/-- Same, with upstream's `triangularLattice` in place of `A`. -/
theorem periodic_minSep_eq_of_energy' {n : ℕ} [NeZero n] (L : Submodule ℤ Plane) [DiscreteTopology L]
    [IsZLattice ℝ L] (v : Fin n → Plane) (hv : ∀ i j, v i - v j ∈ L → i = j)
    (hcov : ZLattice.covolume L = n) (a : ℕ → ℝ) (ha : Tendsto a atTop atTop) (ha1 : ∀ k, 1 ≤ a k)
    (hE : ∀ k, OAI.TriangularUniversal.energy (OAI.TriangularUniversal.gaussPot (a k))
      (ofZLattice L v hv).carrier =
      OAI.TriangularUniversal.energy (OAI.TriangularUniversal.gaussPot (a k))
        OAI.TriangularUniversal.triangularLattice) :
    ∃ r : ℝ, 0 < r ∧ (∀ p : PairIdx L v, r ≤ pairDist L v p) ∧ (∃ p, pairDist L v p = r) ∧
      r = triMinDist := by
  refine periodic_minSep_eq_of_energy L v hv hcov a ha ha1 (fun k => ?_)
  rw [A_eq_triangularLattice]
  exact hE k

/-- `periodic_unique_single_gaussian_upEnergy` with upstream's `energy`, `gaussPot` and `A`. -/
theorem periodic_unique_single_gaussian_energy (h_pack : PeriodicMaxPackingUnique)
    {n : ℕ} [NeZero n] (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (v : Fin n → Plane) (hv : ∀ i j, v i - v j ∈ Λ → i = j) (hcov : ZLattice.covolume Λ = n)
    (α₀ : ℝ) (hα₀ : 0 < α₀) (f : Plane → ℝ) (T : ℝ)
    (hdef : DeficitIdentity Λ v α₀ f T) (hmin : Minorant α₀ f) (hstrict : FirstShellStrict α₀ f)
    (hT : 0 ≤ T)
    (hsum : Summable fun p : PairIdx Λ v => gaussW α₀ (pairDisp Λ v p) - f (pairDisp Λ v p))
    (hE : OAI.TriangularUniversal.energy (OAI.AtomicTriangular.gaussPot α₀) (ofZLattice Λ v hv).carrier =
      OAI.TriangularUniversal.energy (OAI.AtomicTriangular.gaussPot α₀) OAI.AtomicTriangular.A) :
    CongruentToA (ofZLattice Λ v hv).carrier :=
  periodic_unique_single_gaussian_upEnergy h_pack Λ v hv hcov α₀ hα₀ f T hdef hmin hstrict hT hsum hE

end Restate

/-! ## (3) The actual upstream minorant `f_α` -/

section Minorant

/-- Upstream's `f_α`: the first component of `gaussianPair α hα` (defined for every `α > 0`). -/
noncomputable def fAlpha (α : ℝ) (hα : 0 < α) : Plane → ℝ :=
  ((OAI.AtomicTriangular.gaussianPair α hα).first : Plane → ℝ)

/-- `f_α ≤ G_α` everywhere (upstream field `GaussianPair.minorant`). -/
theorem fAlpha_le (α : ℝ) (hα : 0 < α) (x : Plane) : fAlpha α hα x ≤ gaussW α x :=
  (OAI.AtomicTriangular.gaussianPair α hα).minorant x

/-- **The `Minorant` hypothesis of `PeriodicDeficit` holds for upstream's `f_α`, for every `α > 0`.** -/
theorem fAlpha_minorant (α : ℝ) (hα : 0 < α) : Minorant α (fAlpha α hα) :=
  fun x _ => fAlpha_le α hα x

/-- `f_α` is radial (upstream field). -/
theorem fAlpha_radial (α : ℝ) (hα : 0 < α) : OAI.AtomicTriangular.Radial (fAlpha α hα) :=
  (OAI.AtomicTriangular.gaussianPair α hα).first_radial

/-- The Fourier transform of `f_α` is the (real, nonnegative) second component (upstream fields). -/
theorem fAlpha_fourier_nonneg (α : ℝ) (hα : 0 < α) (w : Plane) :
    OAI.AtomicTriangular.realFourier (fAlpha α hα) w =
        ((OAI.AtomicTriangular.gaussianPair α hα).second w : ℂ) ∧
      0 ≤ (OAI.AtomicTriangular.gaussianPair α hα).second w :=
  ⟨(OAI.AtomicTriangular.gaussianPair α hα).fourier_first w,
    (OAI.AtomicTriangular.gaussianPair α hα).positive w⟩

/-- Contact: `f_α = G_α` on `A \ {0}` (upstream `contact` + `A_radial_node`). -/
theorem fAlpha_contact (α : ℝ) (hα : 0 < α) {x : Plane} (hx : x ∈ OAI.AtomicTriangular.A) (hx0 : x ≠ 0) :
    fAlpha α hα x = gaussW α x := by
  obtain ⟨m, hm⟩ := OAI.AtomicTriangular.A_radial_node hx hx0
  exact (OAI.AtomicTriangular.gaussianPair α hα).contact x m hm

/-- All deficit terms of `A` vanish for `f_α`. -/
theorem fAlpha_contact_A (α : ℝ) (hα : 0 < α) (p : PairIdx latticeA zeroV) :
    gaussW α (pairDisp latticeA zeroV p) - fAlpha α hα (pairDisp latticeA zeroV p) = 0 := by
  have hmem : pairDisp latticeA zeroV p ∈ OAI.AtomicTriangular.A := by
    have : pairDisp latticeA zeroV p = (p.1.2 : Plane) := by simp [pairDisp, zeroV]
    rw [this]
    exact mem_latticeA.1 p.1.2.2
  rw [fAlpha_contact α hα hmem (pairDisp_ne_zero latticeA zeroV p), sub_self]

/-- **Paper eq. (10) for our `EA`**: `E_α(A) = f̂_α(0) - f_α(0)` for every `α > 0`, from upstream's
`sharp_value`, `gaussianPair_poisson`, `lattice_energy_eq` and our G4 bridge. -/
theorem EA_eq_sharp_value (α : ℝ) (hα : 0 < α) :
    EA α = (OAI.AtomicTriangular.gaussianPair α hα).second 0 -
      (OAI.AtomicTriangular.gaussianPair α hα).first 0 := by
  set p := OAI.AtomicTriangular.gaussianPair α hα
  have h1 := p.sharp_value (OAI.AtomicTriangular.gaussianPair_poisson α hα)
  rw [OAI.AtomicTriangular.latticeEnergy_eq_support, OAI.TriangularUniversal.lattice_energy_eq,
    ← A_eq_triangularLattice] at h1
  have hAc : (ofZLattice latticeA zeroV (fun i j _ => Subsingleton.elim i j)).carrier =
      OAI.AtomicTriangular.A := periodicA_carrier
  have h2 := upEnergy_gauss_eq latticeA zeroV (fun i j _ => Subsingleton.elim i j)
    (by rw [covolume_latticeA]; norm_num) hα
  rw [hAc] at h2
  have h3 : ENNReal.ofReal (EA α) = ENNReal.ofReal (p.second 0 - p.first 0) := by
    rw [← h1]
    have : UpEnergy (UpGaussPot α) OAI.AtomicTriangular.A =
        OAI.TriangularUniversal.energy (OAI.AtomicTriangular.gaussPot α) OAI.AtomicTriangular.A := rfl
    rw [← this, h2]
    simp [EA]
  have hsum : Summable fun q : PairIdx latticeA zeroV =>
      Real.exp (-π * α * (pairDist latticeA zeroV q) ^ 2) :=
    (summable_gauss_pairs_alpha latticeA hα zeroV).subtype _
  obtain ⟨q, _⟩ := pairDist_A_attained
  have hEA : 0 < EA α := hsum.tsum_pos (fun _ => (Real.exp_pos _).le) q (Real.exp_pos _)
  have hpos : 0 < p.second 0 - p.first 0 := by
    by_contra hle
    rw [not_lt] at hle
    rw [ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_eq_zero] at h3
    linarith
  exact (ENNReal.ofReal_eq_ofReal_iff hEA.le hpos.le).1 h3

/-- **Single-Gaussian uniqueness with the actual upstream minorant.** As
`periodic_unique_single_gaussian_energy`, with `f := fAlpha α₀ hα₀`; the `Minorant` hypothesis is now proved.
Still [Tier L] hypotheses: `DeficitIdentity` (eq. (14), Poisson; `docs/TODO_POISSON.md`), `FirstShellStrict`
(Lemma 4.2), `0 ≤ T`, summability, `h_pack`. -/
theorem periodic_unique_single_gaussian_fAlpha (h_pack : PeriodicMaxPackingUnique)
    {n : ℕ} [NeZero n] (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (v : Fin n → Plane) (hv : ∀ i j, v i - v j ∈ Λ → i = j) (hcov : ZLattice.covolume Λ = n)
    (α₀ : ℝ) (hα₀ : 0 < α₀) (T : ℝ)
    (hdef : DeficitIdentity Λ v α₀ (fAlpha α₀ hα₀) T) (hstrict : FirstShellStrict α₀ (fAlpha α₀ hα₀))
    (hT : 0 ≤ T)
    (hsum : Summable fun p : PairIdx Λ v =>
      gaussW α₀ (pairDisp Λ v p) - fAlpha α₀ hα₀ (pairDisp Λ v p))
    (hE : OAI.TriangularUniversal.energy (OAI.AtomicTriangular.gaussPot α₀) (ofZLattice Λ v hv).carrier =
      OAI.TriangularUniversal.energy (OAI.AtomicTriangular.gaussPot α₀) OAI.AtomicTriangular.A) :
    CongruentToA (ofZLattice Λ v hv).carrier :=
  periodic_unique_single_gaussian_energy h_pack Λ v hv hcov α₀ hα₀ (fAlpha α₀ hα₀) T hdef
    (fAlpha_minorant α₀ hα₀) hstrict hT hsum hE

/-- Positive control: for `C = A`, `f_α` and `T = 0`, the deficit identity holds (both sides `0`), and the
deficit terms are summable. Not a proof of the identity in general. -/
theorem ctl_deficit_A_fAlpha (α : ℝ) (hα : 0 < α) :
    DeficitIdentity latticeA zeroV α (fAlpha α hα) 0 ∧
      Summable (fun p : PairIdx latticeA zeroV =>
        gaussW α (pairDisp latticeA zeroV p) - fAlpha α hα (pairDisp latticeA zeroV p)) := by
  have hE : EPer latticeA zeroV α = EA α := by simp [EPer, EA]
  refine ⟨?_, ?_⟩
  · unfold DeficitIdentity
    rw [hE, funext (fAlpha_contact_A α hα)]
    simp
  · rw [funext (fAlpha_contact_A α hα)]
    exact summable_zero

end Minorant

end TriangularPeriodic

#print axioms TriangularPeriodic.upDiskPoints_eq_diskPoints
#print axioms TriangularPeriodic.upEnergy_eq_energy
#print axioms TriangularPeriodic.upGaussPot_eq
#print axioms TriangularPeriodic.A_eq_triangularLattice
#print axioms TriangularPeriodic.ofZLattice_densityOne
#print axioms TriangularPeriodic.periodic_locallyFinite
#print axioms TriangularPeriodic.energy_gaussPot_ofZLattice
#print axioms TriangularPeriodic.periodic_minSep_eq_of_energy
#print axioms TriangularPeriodic.periodic_minSep_eq_of_energy'
#print axioms TriangularPeriodic.periodic_unique_single_gaussian_energy
#print axioms TriangularPeriodic.fAlpha_minorant
#print axioms TriangularPeriodic.fAlpha_contact_A
#print axioms TriangularPeriodic.EA_eq_sharp_value
#print axioms TriangularPeriodic.periodic_unique_single_gaussian_fAlpha
#print axioms TriangularPeriodic.ctl_deficit_A_fAlpha
