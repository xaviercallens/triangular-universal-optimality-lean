import Triangular.Poisson2Inst
import Triangular.Poisson2Def
import Triangular.PeriodicUpstream
import OAI.Analysis.Triangular.Energy.PairPoisson

/-!
# F15-L: shifted Poisson summation for the real upstream minorant `f_α`, and `DeficitIdentity` discharged

`docs/TODO_POISSON.md` asked for a theorem replacing the hypothesis `DeficitIdentity` of `PeriodicDeficit` for the
upstream minorant `fAlpha α hα = (gaussianPair α hα).first`. A4 (`Poisson2*.lean`) reduced it to one hypothesis,
`ShiftedPoisson L b fAlpha f̂`, and proved shifted Poisson on any rank-2 lattice for Gaussian superpositions
`x ↦ Λ(t ↦ u(t) e^{-π z(t) ‖x‖²})` (`lattice_poisson_clm`). This file proves that the upstream `f_α` is such a
superposition (a finite sum of them, times real constants), for every `α > 0`:

* upstream (`Energy/PairPoisson.lean`): `inputComplex a x = tail_a(atom_h x) + finite_a(atom_H x)` and
  `outputComplex a ξ = tail_a(dualAtom_0 ξ) + finite_a(dualAtom_1 ξ)`, with continuous linear functionals
  `tailSpectral a, finiteSpectral a : C(Spectrum, ℂ) →L[ℂ] ℂ` on the compact `Spectrum = [-5/6, 5/6]`;
* `atom_k x (t) = e^{-π z_k(t) ‖x‖²}` with `z_k(t) = b (k - i t)` (`Re z_k = b k > 0`), and
  `dualAtom_q ξ (t) = z(t)⁻¹ e^{-π ‖ξ‖² / z(t)}` (upstream `dualAtom_gaussian`): so `(atom, dualAtom)` is the pair
  `(atomX 1 z, dualX 1 z)` of `Poisson2Inst`, and `(dualAtom, atom)` is the pair `(atomX z⁻¹ z⁻¹, dualX z⁻¹ z⁻¹)`;
* hence `ShiftedPoissonC (pairComplex a₁ a₂) (pairComplex a₂ a₁)`; upstream `pairComplex_eq` says these complex
  functions are the real `pairSchwartz` values, so the real `ShiftedPoisson` holds;
* large case `α ≥ 1`: `f_α`, `f̂_α` are `N⁻¹ • pairSchwartz` (`actualSchwartz 0/1`); reciprocal case `α < 1`:
  `f_α = G_α - α⁻¹ g₂`, `f̂_α = α⁻¹ (G_{α⁻¹} - g₁)` with `(g₁, g₂)` the large pair at `α⁻¹`; Gaussian case from
  `shiftedPoisson_gauss`. Linear combinations of shifted-Poisson pairs are shifted-Poisson pairs.

Results:
* `shiftedPoisson_fAlpha`: `ShiftedPoisson L b (fAlpha α hα) (gaussianPair α hα).second` for every `α > 0`, every
  rank-2 lattice `L` and `ℤ`-basis `b`;
* `deficitIdentity_fAlpha`: `DeficitIdentity Λ v α (fAlpha α hα) T` with `T = Tpaper ≥ 0`, and the deficit terms are
  summable (paper eq. (14));
* `periodic_unique_single_gaussian_fAlpha_poisson`: `periodic_unique_single_gaussian_fAlpha` with the hypotheses
  `DeficitIdentity`, `0 ≤ T` and summability removed. Remaining hypotheses: `h_pack` (Thue / Fejes Tóth),
  `FirstShellStrict` (paper Lemma 4.2), and the energy equality itself.
No custom axiom, no `sorry`. Existing statements are not modified.
-/

namespace TriangularPeriodic

open scoped RealInnerProductSpace
open Real
open Poisson2

set_option linter.unusedSectionVars false

/-! ## (1) Complex-valued shifted Poisson pairs and their linear closure -/

section spc

variable (L : Submodule ℤ Plane) [DiscreteTopology L] [IsZLattice ℝ L] (b : Module.Basis (Fin 2) ℤ L)

/-- Complex-valued version of `ShiftedPoisson`: `Σ_{l ∈ L} F(c + l) = (1/covol L) Σ_p F̂(ξ_p) e^{2πi⟨ξ_p, c⟩}`
with both summabilities, for every `c`. -/
def ShiftedPoissonC (F Fh : Plane → ℂ) : Prop :=
  (∀ c : Plane, Summable fun l : L => F (c + (l : Plane))) ∧
  (∀ c : Plane, Summable fun p : ℤ × ℤ =>
    Fh (xi L b p) * Complex.exp (2 * π * Complex.I * ((inner ℝ (xi L b p) c : ℝ) : ℂ))) ∧
  ∀ c : Plane, ∑' l : L, F (c + (l : Plane)) =
    ((1 / ZLattice.covolume L : ℝ) : ℂ) * ∑' p : ℤ × ℤ,
      Fh (xi L b p) * Complex.exp (2 * π * Complex.I * ((inner ℝ (xi L b p) c : ℝ) : ℂ))

theorem spc_congr {F Fh G Gh : Plane → ℂ} (hP : ShiftedPoissonC L b F Fh) (hF : ∀ x, F x = G x)
    (hFh : ∀ ξ, Fh ξ = Gh ξ) : ShiftedPoissonC L b G Gh := by
  have e1 : F = G := funext hF
  have e2 : Fh = Gh := funext hFh
  subst e1 e2
  exact hP

theorem spc_add {F₁ Fh₁ F₂ Fh₂ : Plane → ℂ} (h₁ : ShiftedPoissonC L b F₁ Fh₁)
    (h₂ : ShiftedPoissonC L b F₂ Fh₂) :
    ShiftedPoissonC L b (fun x => F₁ x + F₂ x) (fun ξ => Fh₁ ξ + Fh₂ ξ) := by
  obtain ⟨a1, b1, c1⟩ := h₁
  obtain ⟨a2, b2, c2⟩ := h₂
  refine ⟨fun c => (a1 c).add (a2 c), fun c => ?_, fun c => ?_⟩
  · simpa only [add_mul] using (b1 c).add (b2 c)
  · simp only [add_mul]
    rw [(a1 c).tsum_add (a2 c), (b1 c).tsum_add (b2 c), c1 c, c2 c, mul_add]

theorem spc_smul (a : ℂ) {F Fh : Plane → ℂ} (hP : ShiftedPoissonC L b F Fh) :
    ShiftedPoissonC L b (fun x => a * F x) (fun ξ => a * Fh ξ) := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨fun c => (h1 c).mul_left a, fun c => ?_, fun c => ?_⟩
  · simpa only [mul_assoc] using (h2 c).mul_left a
  · simp only [mul_assoc]
    rw [tsum_mul_left, tsum_mul_left, h3 c]
    ring_nf

/-- The real `ShiftedPoisson` is the complex one for the real-valued casts. -/
theorem shiftedPoisson_iff_C (f fh : Plane → ℝ) :
    ShiftedPoisson L b f fh ↔ ShiftedPoissonC L b (fun x => (f x : ℂ)) (fun ξ => (fh ξ : ℂ)) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun c => Complex.summable_ofReal.2 (h1 c), h2, fun c => ?_⟩
    rw [← h3 c, Complex.ofReal_tsum]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun c => Complex.summable_ofReal.1 (h1 c), h2, fun c => ?_⟩
    rw [Complex.ofReal_tsum, h3 c]

theorem sp_congr {f fh g gh : Plane → ℝ} (hP : ShiftedPoisson L b f fh) (hf : ∀ x, f x = g x)
    (hfh : ∀ ξ, fh ξ = gh ξ) : ShiftedPoisson L b g gh := by
  have e1 : f = g := funext hf
  have e2 : fh = gh := funext hfh
  subst e1 e2
  exact hP

theorem sp_add {f₁ fh₁ f₂ fh₂ : Plane → ℝ} (h₁ : ShiftedPoisson L b f₁ fh₁)
    (h₂ : ShiftedPoisson L b f₂ fh₂) :
    ShiftedPoisson L b (fun x => f₁ x + f₂ x) (fun ξ => fh₁ ξ + fh₂ ξ) := by
  rw [shiftedPoisson_iff_C] at h₁ h₂ ⊢
  exact spc_congr L b (spc_add L b h₁ h₂) (fun x => by push_cast; rfl) (fun ξ => by push_cast; rfl)

theorem sp_smul (a : ℝ) {f fh : Plane → ℝ} (hP : ShiftedPoisson L b f fh) :
    ShiftedPoisson L b (fun x => a * f x) (fun ξ => a * fh ξ) := by
  rw [shiftedPoisson_iff_C] at hP ⊢
  exact spc_congr L b (spc_smul L b (a : ℂ) hP) (fun x => by push_cast; rfl) (fun ξ => by push_cast; rfl)

/-- `lattice_poisson_clm` (A4) as a `ShiftedPoissonC` pair. -/
theorem spc_clm {X : Type*} [TopologicalSpace X] [CompactSpace X] (u z : C(X, ℂ)) (hz : ∀ t, 0 < (z t).re)
    (Λ : C(X, ℂ) →L[ℂ] ℂ) :
    ShiftedPoissonC L b (fun x => Λ (atomX u z x)) (fun ξ => Λ (dualX u z hz ξ)) :=
  ⟨fun c => (lattice_poisson_clm u z L b hz Λ c).1, fun c => (lattice_poisson_clm u z L b hz Λ c).2.1,
    fun c => (lattice_poisson_clm u z L b hz Λ c).2.2⟩

end spc

/-! ## (2) The upstream spectral atoms are Gaussian superpositions -/

section atoms

open OAI.AtomicTriangular.Construction (Spectrum atomFunction atomFunction_apply dualAtomFunction
  dualAtom_gaussian spectralParameter spectralParameter_pos damping damping_pos radial InputCoefficients
  inputComplex outputComplex tailSpectral finiteSpectral inputComplex_spectral_atoms outputComplex_spectral_atoms
  pairComplex pairComplex_eq pairSchwartz)

/-- `z_k(t) = b (k - i t)` on `Spectrum`. -/
noncomputable def specZ (k : ℝ) : C(Spectrum, ℂ) :=
  ⟨fun t => spectralParameter k t.val, by unfold spectralParameter; fun_prop⟩

theorem specZ_apply (k : ℝ) (t : Spectrum) : specZ k t = spectralParameter k t.val := rfl

theorem specZ_re {k : ℝ} (hk : 0 < k) (t : Spectrum) : 0 < (specZ k t).re := spectralParameter_pos hk t.val

theorem specZ_ne {k : ℝ} (hk : 0 < k) (t : Spectrum) : specZ k t ≠ 0 := fun h0 => by
  have := specZ_re hk t
  rw [h0, Complex.zero_re] at this
  exact lt_irrefl _ this

/-- `z_k(t)⁻¹` on `Spectrum`. -/
noncomputable def specZinv (k : ℝ) (hk : 0 < k) : C(Spectrum, ℂ) :=
  ⟨fun t => (specZ k t)⁻¹, (specZ k).continuous.inv₀ (specZ_ne hk)⟩

theorem specZinv_apply {k : ℝ} (hk : 0 < k) (t : Spectrum) : specZinv k hk t = (specZ k t)⁻¹ := rfl

theorem specZinv_re {k : ℝ} (hk : 0 < k) (t : Spectrum) : 0 < (specZinv k hk t).re := by
  rw [specZinv_apply, Complex.inv_re]
  exact div_pos (specZ_re hk t) (Complex.normSq_pos.2 (specZ_ne hk t))

theorem atomX_specZ (k : ℝ) (x : Plane) : atomX 1 (specZ k) x = atomFunction k x := by
  ext t
  rw [atomX_apply, atomFunction_apply, ContinuousMap.one_apply, one_mul, ← Complex.exp_add, specZ_apply]
  congr 1
  simp only [spectralParameter, radial]
  push_cast
  ring

theorem dualX_specZ (q : Fin 2) (ξ : Plane) :
    dualX 1 (specZ (damping q)) (specZ_re (damping_pos q)) ξ = dualAtomFunction q ξ := by
  ext t
  rw [dualX_apply, dualAtom_gaussian, ContinuousMap.one_apply, one_mul, specZ_apply]
  have hne := specZ_ne (damping_pos q) t
  rw [specZ_apply] at hne
  push_cast
  rw [one_div]
  congr 1
  congr 1
  field_simp

theorem atomX_specZinv (q : Fin 2) (x : Plane) :
    atomX (specZinv (damping q) (damping_pos q)) (specZinv (damping q) (damping_pos q)) x =
      dualAtomFunction q x := by
  ext t
  rw [atomX_apply, dualAtom_gaussian, specZinv_apply, specZ_apply]
  push_cast
  congr 1
  congr 1
  ring

theorem dualX_specZinv (q : Fin 2) (ξ : Plane) :
    dualX (specZinv (damping q) (damping_pos q)) (specZinv (damping q) (damping_pos q))
      (specZinv_re (damping_pos q)) ξ = atomFunction (damping q) ξ := by
  rw [← atomX_specZ]
  ext t
  rw [dualX_apply, atomX_apply, specZinv_apply, ContinuousMap.one_apply]
  have hne := specZ_ne (damping_pos q) t
  push_cast
  field_simp

theorem damping_zero : damping 0 = OAI.AtomicTriangular.Construction.h := by
  unfold damping; simp

theorem damping_one : damping 1 = OAI.AtomicTriangular.Construction.H := by
  unfold damping; simp

variable (L : Submodule ℤ Plane) [DiscreteTopology L] [IsZLattice ℝ L] (b : Module.Basis (Fin 2) ℤ L)

/-- Upstream's `inputComplex a` and `outputComplex a` form a shifted Poisson pair on every rank-2 lattice. -/
theorem spc_input (a : InputCoefficients) : ShiftedPoissonC L b (inputComplex a) (outputComplex a) := by
  have h0 := spc_clm L b 1 (specZ (damping 0)) (specZ_re (damping_pos 0)) (tailSpectral a)
  have h1 := spc_clm L b 1 (specZ (damping 1)) (specZ_re (damping_pos 1)) (finiteSpectral a)
  refine spc_congr L b (spc_add L b h0 h1) (fun x => ?_) (fun ξ => ?_)
  · rw [inputComplex_spectral_atoms, atomX_specZ, atomX_specZ, damping_zero, damping_one]
  · rw [outputComplex_spectral_atoms, dualX_specZ, dualX_specZ]

/-- And `(outputComplex a, inputComplex a)` as well. -/
theorem spc_output (a : InputCoefficients) : ShiftedPoissonC L b (outputComplex a) (inputComplex a) := by
  have h0 := spc_clm L b (specZinv (damping 0) (damping_pos 0)) (specZinv (damping 0) (damping_pos 0))
    (specZinv_re (damping_pos 0)) (tailSpectral a)
  have h1 := spc_clm L b (specZinv (damping 1) (damping_pos 1)) (specZinv (damping 1) (damping_pos 1))
    (specZinv_re (damping_pos 1)) (finiteSpectral a)
  refine spc_congr L b (spc_add L b h0 h1) (fun x => ?_) (fun ξ => ?_)
  · rw [outputComplex_spectral_atoms, atomX_specZinv, atomX_specZinv]
  · rw [inputComplex_spectral_atoms, dualX_specZinv, dualX_specZinv, damping_zero, damping_one]

theorem spc_pairComplex (a₁ a₂ : InputCoefficients) :
    ShiftedPoissonC L b (pairComplex a₁ a₂) (pairComplex a₂ a₁) := by
  refine spc_congr L b (spc_add L b (spc_input L b a₁) (spc_output L b a₂)) (fun x => rfl) (fun ξ => ?_)
  simp only [pairComplex, Pi.add_apply]
  ring

/-- **Real shifted Poisson for upstream's `pairSchwartz a₁ a₂`, with transform `pairSchwartz a₂ a₁`.** -/
theorem shiftedPoisson_pairSchwartz (a₁ a₂ : InputCoefficients) :
    ShiftedPoisson L b (pairSchwartz a₁ a₂) (pairSchwartz a₂ a₁) := by
  rw [shiftedPoisson_iff_C]
  exact spc_congr L b (spc_pairComplex L b a₁ a₂) (fun x => pairComplex_eq a₁ a₂ x)
    (fun ξ => pairComplex_eq a₂ a₁ ξ)

end atoms

/-! ## (3) The upstream pair `(f_α, f̂_α)` for every `α > 0` -/

section falpha

open OAI.AtomicTriangular.Construction (Z actualSchwartz actualInput normalizingDen pairSchwartz)
open OAI.AtomicTriangular (gaussianPair largeGaussianPair reciprocalGaussianPair gaussianSchwartz_apply)

variable (L : Submodule ℤ Plane) [DiscreteTopology L] [IsZLattice ℝ L] (b : Module.Basis (Fin 2) ℤ L)

theorem shiftedPoisson_actual {z : ℝ} (hz : 0 < z) (hzB : z ≤ Z) :
    ShiftedPoisson L b (actualSchwartz 0 z hz hzB) (actualSchwartz 1 z hz hzB) ∧
      ShiftedPoisson L b (actualSchwartz 1 z hz hzB) (actualSchwartz 0 z hz hzB) := by
  have e0 : ∀ x, (normalizingDen z)⁻¹ * pairSchwartz (actualInput 0 z hz hzB) (actualInput 1 z hz hzB) x =
      actualSchwartz 0 z hz hzB x := fun x => by
    simp only [actualSchwartz, SchwartzMap.smul_apply, smul_eq_mul]
    rfl
  have e1 : ∀ x, (normalizingDen z)⁻¹ * pairSchwartz (actualInput 1 z hz hzB) (actualInput 0 z hz hzB) x =
      actualSchwartz 1 z hz hzB x := fun x => by
    simp only [actualSchwartz, SchwartzMap.smul_apply, smul_eq_mul]
    rfl
  exact ⟨sp_congr L b (sp_smul L b _ (shiftedPoisson_pairSchwartz L b _ _)) e0 e1,
    sp_congr L b (sp_smul L b _ (shiftedPoisson_pairSchwartz L b _ _)) e1 e0⟩

/-- **Shifted Poisson summation for the real upstream minorant `f_α` and its transform `f̂_α`**, every `α > 0`,
every rank-2 lattice and `ℤ`-basis. -/
theorem shiftedPoisson_fAlpha (α : ℝ) (hα : 0 < α) :
    ShiftedPoisson L b (fAlpha α hα) (gaussianPair α hα).second := by
  by_cases h1 : 1 ≤ α
  · have e : gaussianPair α hα = largeGaussianPair h1 := by rw [gaussianPair, dif_pos h1]
    have hP : ShiftedPoisson L b (largeGaussianPair h1).first (largeGaussianPair h1).second :=
      (shiftedPoisson_actual L b (OAI.AtomicTriangular.Construction.gaussianZ_bounds h1).1
        (OAI.AtomicTriangular.Construction.gaussianZ_bounds h1).2.le).1
    unfold fAlpha
    rw [e]
    exact hP
  · have h1' : 1 ≤ α⁻¹ := (one_le_inv₀ hα).mpr (le_of_not_ge h1)
    have e : gaussianPair α hα = reciprocalGaussianPair hα (largeGaussianPair h1') := by
      rw [gaussianPair, dif_neg h1]
    set p := largeGaussianPair h1' with hp
    have hG := shiftedPoisson_gauss L b hα
    have hP : ShiftedPoisson L b p.second p.first :=
      (shiftedPoisson_actual L b (OAI.AtomicTriangular.Construction.gaussianZ_bounds h1').1
        (OAI.AtomicTriangular.Construction.gaussianZ_bounds h1').2.le).2
    unfold fAlpha
    rw [e]
    refine sp_congr L b (sp_add L b hG (sp_smul L b (-α⁻¹) hP)) (fun x => ?_) (fun ξ => ?_)
    · have : (reciprocalGaussianPair hα p).first x =
          OAI.AtomicTriangular.gaussianSchwartz α hα x - α⁻¹ * p.second x := rfl
      rw [this, gaussianSchwartz_apply, OAI.AtomicTriangular.gaussian]
      ring
    · have : (reciprocalGaussianPair hα p).second ξ =
          α⁻¹ * (OAI.AtomicTriangular.gaussianSchwartz α⁻¹ (inv_pos.mpr hα) ξ - p.first ξ) := rfl
      rw [this, gaussianSchwartz_apply, OAI.AtomicTriangular.gaussian]
      ring

end falpha

/-! ## (4) `DeficitIdentity` for `f_α`, and the uniqueness theorem without it -/

section deficit

open OAI.AtomicTriangular (gaussianPair)

/-- Every rank-2 `ℤ`-lattice of the plane has a `ℤ`-basis indexed by `Fin 2`. -/
theorem exists_basis_fin2 (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    Nonempty (Module.Basis (Fin 2) ℤ Λ) := by
  have h2 : Module.finrank ℤ Λ = 2 := by
    rw [ZLattice.rank ℝ Λ]
    simp
  exact ⟨Module.finBasisOfFinrankEq ℤ Λ h2⟩

/-- `T = Tpaper ≥ 0` for `f̂_α` (upstream `positive`: `f̂_α ≥ 0`). -/
theorem Tpaper_fAlpha_nonneg {n : ℕ} (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (v : Fin n → Plane) (b : Module.Basis (Fin 2) ℤ Λ) (α : ℝ) (hα : 0 < α) :
    0 ≤ Tpaper Λ v b (gaussianPair α hα).second := by
  unfold Tpaper
  refine mul_nonneg (by positivity) (tsum_nonneg fun p => ?_)
  split_ifs
  · exact le_rfl
  · exact mul_nonneg ((gaussianPair α hα).positive _) (Complex.normSq_nonneg _)

/-- **Paper eq. (14) for the upstream `f_α`, proved.** For a periodic configuration of covolume `n` with `n`
distinct cosets, every `α > 0` and every `ℤ`-basis `b`: `DeficitIdentity` holds with `T = Tpaper ≥ 0`
(`T = (1/n²) Σ_{p ≠ 0} f̂_α(ξ_p) |S(ξ_p)|²`), and the deficit terms are summable. -/
theorem deficitIdentity_fAlpha {n : ℕ} [NeZero n] (Λ : Submodule ℤ Plane) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (v : Fin n → Plane) (hv : ∀ i j, v i - v j ∈ Λ → i = j)
    (hcov : ZLattice.covolume Λ = n) (b : Module.Basis (Fin 2) ℤ Λ) (α : ℝ) (hα : 0 < α) :
    DeficitIdentity Λ v α (fAlpha α hα) (Tpaper Λ v b (gaussianPair α hα).second) ∧
      Summable (fun p : PairIdx Λ v => gaussW α (pairDisp Λ v p) - fAlpha α hα (pairDisp Λ v p)) ∧
      0 ≤ Tpaper Λ v b (gaussianPair α hα).second := by
  obtain ⟨h1, h2⟩ := deficit_identity_of_poisson Λ v hv hcov b hα (fAlpha α hα) (gaussianPair α hα).second
    (shiftedPoisson_fAlpha Λ b α hα) (EA_eq_sharp_value α hα)
  exact ⟨h1, h2, Tpaper_fAlpha_nonneg Λ v b α hα⟩

/-- **Single-Gaussian periodic uniqueness with the upstream `f_α`, Poisson hypothesis removed.** As
`periodic_unique_single_gaussian_fAlpha`, without the hypotheses `DeficitIdentity` (now `deficitIdentity_fAlpha`),
`0 ≤ T` and summability of the deficit terms. Remaining hypotheses: `h_pack` (Thue / Fejes Tóth, [Tier L]),
`FirstShellStrict α₀ f_α` (paper Lemma 4.2, [Tier L]) and the energy equality. -/
theorem periodic_unique_single_gaussian_fAlpha_poisson (h_pack : PeriodicMaxPackingUnique)
    {n : ℕ} [NeZero n] (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (v : Fin n → Plane) (hv : ∀ i j, v i - v j ∈ Λ → i = j) (hcov : ZLattice.covolume Λ = n)
    (α₀ : ℝ) (hα₀ : 0 < α₀) (hstrict : FirstShellStrict α₀ (fAlpha α₀ hα₀))
    (hE : OAI.TriangularUniversal.energy (OAI.AtomicTriangular.gaussPot α₀) (ofZLattice Λ v hv).carrier =
      OAI.TriangularUniversal.energy (OAI.AtomicTriangular.gaussPot α₀) OAI.AtomicTriangular.A) :
    CongruentToA (ofZLattice Λ v hv).carrier := by
  obtain ⟨b⟩ := exists_basis_fin2 Λ
  obtain ⟨hdef, hsum, hT⟩ := deficitIdentity_fAlpha Λ v hv hcov b α₀ hα₀
  exact periodic_unique_single_gaussian_fAlpha h_pack Λ v hv hcov α₀ hα₀ _ hdef hstrict hT hsum hE

/-- Consistency check at `A` (`n = 1`): the proved identity specialises to the configuration `A` itself; together
with `ctl_deficit_A_fAlpha` (identity with `T = 0`) it forces `Tpaper = 0` for `A`, i.e. `f̂_α` vanishes on the
dual-lattice terms that `A` sees (paper's zeros of `f̂_α`). -/
theorem ctl_Tpaper_A_zero (b : Module.Basis (Fin 2) ℤ latticeA) (α : ℝ) (hα : 0 < α) :
    Tpaper latticeA zeroV b (gaussianPair α hα).second = 0 := by
  have hcov : ZLattice.covolume latticeA = ((1 : ℕ) : ℝ) := by rw [covolume_latticeA]; norm_num
  obtain ⟨h1, -, -⟩ := deficitIdentity_fAlpha latticeA zeroV (fun i j _ => Subsingleton.elim i j) hcov b α hα
  obtain ⟨h0, -⟩ := ctl_deficit_A_fAlpha α hα
  unfold DeficitIdentity at h1 h0
  linarith

end deficit

end TriangularPeriodic

#print axioms TriangularPeriodic.shiftedPoisson_pairSchwartz
#print axioms TriangularPeriodic.shiftedPoisson_fAlpha
#print axioms TriangularPeriodic.exists_basis_fin2
#print axioms TriangularPeriodic.Tpaper_fAlpha_nonneg
#print axioms TriangularPeriodic.deficitIdentity_fAlpha
#print axioms TriangularPeriodic.periodic_unique_single_gaussian_fAlpha_poisson
#print axioms TriangularPeriodic.ctl_Tpaper_A_zero
