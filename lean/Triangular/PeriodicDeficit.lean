import Triangular.PeriodicUnique
import Triangular.PeriodicEnergyBridge

/-!
# D8 G5: the algebraic core of the single-Gaussian route (Faulhuber–Petersen, Theorem 1.2(B))

Source: M. Faulhuber, P. Petersen, arXiv:2611.06278, Section 4, "Proof of Theorem 1.2 (B)", equation (14),
Proposition 4.1 (minorant `f_t ≤ G_t`, `f̂_t ≥ 0`) and Lemma 4.2 (`Q_t = G_t - f_t > 0` for `0 < ‖x‖ < d`).
Our parameter `α` is their `t`: `G_α x = exp(-π α ‖x‖²)`, the convention of `PeriodicEnergyBridge`.

What is formalised here is only the *algebra* that turns those analytic inputs into `sep(C) ≥ triMinDist`:

* `DeficitIdentity L v α f T`: the identity (14),
  `E_per(C) - E(A) = (1/n) Σ_{p} (G_α(pairDisp p) - f(pairDisp p)) + T`, the sum over the nonzero pair
  displacements `v i - v j + l` of `C`. In the paper `T = (1/N²) Σ_{ξ ∈ Λ* \ {0}} f̂_t(ξ) |S(ξ)|²`.
  **[Tier L] input, not proved here**: it rests on Poisson summation for the Schwartz function `f_t`
  and on `f̂_t(0) - f_t(0) = E_t(Λ₂)` (their (10)), neither of which is formalised.
* `Minorant α f` (`f ≤ G_α` off `0`, part of their (9)) and `FirstShellStrict α f`
  (`f < G_α` for `0 < ‖x‖ < triMinDist`, their Lemma 4.2, eq. (11)): **[Tier L] inputs, not proved here**.
  G3 found no strict first-shell bound in upstream (`docs/UPSTREAM_CERTIFICATE_AND_ADEQUACY_AUDIT.md`).
* `0 ≤ T` (their `f̂_t ≥ 0`) and summability of the deficit terms: explicit hypotheses.

Kernel-checked results:
* `minSep_ge_of_single_gaussian_eq`: under these hypotheses and `E_per(C) = E(A)` at one `α`, every nonzero
  pair distance of `C` is `≥ triMinDist`.
* `periodic_unique_single_gaussian`: with `h_pack` (Thue / Fejes Tóth, [Tier L], a hypothesis, never an axiom)
  and covolume `n`, such a `C` is congruent to `A`. Variant `periodic_unique_single_gaussian_upEnergy` takes the
  equality of upstream `energy` values instead of coset sums (via `upEnergy_gauss_eq`, needs `α > 0`).
* Positive control `ctl_hyps_consistent_A`: for `C = A` (`n = 1`), every `α`, an explicit `f` and `T = 0`, all
  hypotheses hold simultaneously (the bundle is not vacuous).
* Negative control `ctl_gauss_not_firstShellStrict`: `f = G_α` is a minorant but is *not* first-shell strict.

Negative control (comment): drop `FirstShellStrict`. Take `f = G_α`; then every deficit term is `0`, the identity
reduces to `E_per(C) - E(A) = T`, and with `E_per(C) = E(A)` it only says `T = 0`. No information on the pair
distances survives, so the conclusion `triMinDist ≤ pairDist` cannot follow from the remaining hypotheses; in the
proof below the strictness hypothesis is exactly what turns "deficit term is `0`" into "distance `≥ triMinDist`".
No custom axiom, no `sorry`.
-/

namespace TriangularPeriodic

open Filter Topology Real Set
open OAI.AtomicTriangular (A)

set_option linter.unusedSectionVars false

/-- The Gaussian `G_α x = exp(-π α ‖x‖²)`. -/
noncomputable def gaussW (α : ℝ) (x : Plane) : ℝ := Real.exp (-π * α * ‖x‖ ^ 2)

section Defs

variable {n : ℕ} (L : Submodule ℤ Plane) [DiscreteTopology L] [IsZLattice ℝ L] (v : Fin n → Plane)

/-- The nonzero pair displacement `v i - v j + l` indexed by `p`. -/
def pairDisp (p : PairIdx L v) : Plane := (v p.1.1.1 - v p.1.1.2) + (p.1.2 : Plane)

lemma pairDist_eq_norm (p : PairIdx L v) : pairDist L v p = ‖pairDisp L v p‖ := rfl

lemma pairDisp_ne_zero (p : PairIdx L v) : pairDisp L v p ≠ 0 := p.2

/-- The normalised periodic Gaussian energy `(1/n) Σ' exp(-π α pairDist²)` (as in `PeriodicEnergyBridge`). -/
noncomputable def EPer (α : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑' p : PairIdx L v, Real.exp (-π * α * (pairDist L v p) ^ 2)

/-- The Gaussian energy of `A`, as the coset sum over `PairIdx latticeA zeroV`. -/
noncomputable def EA (α : ℝ) : ℝ :=
  ∑' p : PairIdx latticeA zeroV, Real.exp (-π * α * (pairDist latticeA zeroV p) ^ 2)

/-- **[Tier L] input (arXiv:2611.06278, eq. (14), via Poisson summation; not proved here).**
The deficit identity `E_per(C) - E(A) = (1/n) Σ_p (G_α - f)(pairDisp p) + T`. -/
def DeficitIdentity (α : ℝ) (f : Plane → ℝ) (T : ℝ) : Prop :=
  EPer L v α - EA α = (1 / (n : ℝ)) * ∑' p : PairIdx L v, (gaussW α (pairDisp L v p) - f (pairDisp L v p)) + T

end Defs

/-- **[Tier L] input (arXiv:2611.06278, Proposition 4.1, (9); not proved here).** `f ≤ G_α` off the origin. -/
def Minorant (α : ℝ) (f : Plane → ℝ) : Prop := ∀ x : Plane, x ≠ 0 → f x ≤ gaussW α x

/-- **[Tier L] input (arXiv:2611.06278, Lemma 4.2, (11); not proved here).** `f < G_α` on the punctured
open disk of radius `triMinDist`. -/
def FirstShellStrict (α : ℝ) (f : Plane → ℝ) : Prop :=
  ∀ x : Plane, 0 < ‖x‖ → ‖x‖ < triMinDist → f x < gaussW α x

/-- **Single-Gaussian separation.** If the deficit identity holds with a first-shell-strict minorant `f`, `T ≥ 0`,
summable deficit terms, and `E_per(C) = E(A)` at this single `α`, then every nonzero pair distance of `C` is at
least `triMinDist`. The identity and strictness are [Tier L] inputs (arXiv:2611.06278), hypotheses here. -/
theorem minSep_ge_of_single_gaussian_eq {n : ℕ} [NeZero n] (L : Submodule ℤ Plane) [DiscreteTopology L]
    [IsZLattice ℝ L] (v : Fin n → Plane) (α : ℝ) (f : Plane → ℝ) (T : ℝ)
    (hdef : DeficitIdentity L v α f T) (hmin : Minorant α f) (hstrict : FirstShellStrict α f)
    (hT : 0 ≤ T)
    (hsum : Summable fun p : PairIdx L v => gaussW α (pairDisp L v p) - f (pairDisp L v p))
    (heq : EPer L v α = EA α) :
    ∀ p : PairIdx L v, triMinDist ≤ pairDist L v p := by
  intro p
  by_contra hlt
  rw [not_le] at hlt
  have hnn : ∀ q : PairIdx L v, 0 ≤ gaussW α (pairDisp L v q) - f (pairDisp L v q) :=
    fun q => sub_nonneg.2 (hmin _ (pairDisp_ne_zero L v q))
  have hpos : 0 < gaussW α (pairDisp L v p) - f (pairDisp L v p) := by
    rw [pairDist_eq_norm] at hlt
    exact sub_pos.2 (hstrict _ (norm_pos_iff.2 (pairDisp_ne_zero L v p)) hlt)
  have hS : 0 < ∑' q : PairIdx L v, (gaussW α (pairDisp L v q) - f (pairDisp L v q)) :=
    hsum.tsum_pos hnn p hpos
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : 0 < (1 / (n : ℝ)) * ∑' q : PairIdx L v, (gaussW α (pairDisp L v q) - f (pairDisp L v q)) :=
    mul_pos (by positivity) hS
  unfold DeficitIdentity at hdef
  rw [heq, sub_self] at hdef
  linarith

/-- **Periodic uniqueness from one Gaussian (conditional).** Analogue of `periodic_unique_of_packing` with a single
`α₀` instead of `α_k → ∞`. Inputs: `h_pack` (Thue / Fejes Tóth), the deficit identity and first-shell strictness
(arXiv:2611.06278, eq. (14) and Lemma 4.2), all [Tier L] hypotheses, none proved here. -/
theorem periodic_unique_single_gaussian (h_pack : PeriodicMaxPackingUnique)
    {n : ℕ} [NeZero n] (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (v : Fin n → Plane) (hv : ∀ i j, v i - v j ∈ Λ → i = j) (hcov : ZLattice.covolume Λ = n)
    (α₀ : ℝ) (f : Plane → ℝ) (T : ℝ)
    (hdef : DeficitIdentity Λ v α₀ f T) (hmin : Minorant α₀ f) (hstrict : FirstShellStrict α₀ f)
    (hT : 0 ≤ T)
    (hsum : Summable fun p : PairIdx Λ v => gaussW α₀ (pairDisp Λ v p) - f (pairDisp Λ v p))
    (heq : EPer Λ v α₀ = EA α₀) :
    CongruentToA (ofZLattice Λ v hv).carrier :=
  h_pack n Λ v hv hcov
    (sep_of_pairDist Λ v hv (minSep_ge_of_single_gaussian_eq Λ v α₀ f T hdef hmin hstrict hT hsum heq))

/-- Same as `periodic_unique_single_gaussian`, with the hypothesis of equal upstream `energy` values (the `liminf`
definition, verbatim copy `UpEnergy`) at one `α₀ > 0` instead of equal coset sums. -/
theorem periodic_unique_single_gaussian_upEnergy (h_pack : PeriodicMaxPackingUnique)
    {n : ℕ} [NeZero n] (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (v : Fin n → Plane) (hv : ∀ i j, v i - v j ∈ Λ → i = j) (hcov : ZLattice.covolume Λ = n)
    (α₀ : ℝ) (hα₀ : 0 < α₀) (f : Plane → ℝ) (T : ℝ)
    (hdef : DeficitIdentity Λ v α₀ f T) (hmin : Minorant α₀ f) (hstrict : FirstShellStrict α₀ f)
    (hT : 0 ≤ T)
    (hsum : Summable fun p : PairIdx Λ v => gaussW α₀ (pairDisp Λ v p) - f (pairDisp Λ v p))
    (hE : UpEnergy (UpGaussPot α₀) (ofZLattice Λ v hv).carrier = UpEnergy (UpGaussPot α₀) A) :
    CongruentToA (ofZLattice Λ v hv).carrier := by
  refine periodic_unique_single_gaussian h_pack Λ v hv hcov α₀ f T hdef hmin hstrict hT hsum ?_
  have hAc : (ofZLattice latticeA zeroV (fun i j _ => Subsingleton.elim i j)).carrier = A :=
    periodicA_carrier
  have h1 := upEnergy_gauss_eq Λ v hv hcov hα₀
  have h2 := upEnergy_gauss_eq latticeA zeroV (fun i j _ => Subsingleton.elim i j)
    (by rw [covolume_latticeA]; norm_num) hα₀
  rw [hAc] at h2
  rw [h1, h2] at hE
  have hnn : ∀ {m : ℕ} (L' : Submodule ℤ Plane) [DiscreteTopology L'] [IsZLattice ℝ L'] (w : Fin m → Plane),
      0 ≤ (1 / (m : ℝ)) * ∑' p : PairIdx L' w, Real.exp (-π * α₀ * (pairDist L' w p) ^ 2) :=
    fun _ _ _ _ => mul_nonneg (by positivity) (tsum_nonneg fun _ => (Real.exp_pos _).le)
  rw [ENNReal.ofReal_eq_ofReal_iff (hnn Λ v) (hnn latticeA zeroV)] at hE
  unfold EPer EA
  rw [hE]
  simp

/-! ## Controls -/

/-- The toy auxiliary function of the positive control: `G_α - 1` strictly inside the first shell, `G_α` outside. -/
noncomputable def ctlF (α : ℝ) (x : Plane) : ℝ := if ‖x‖ < triMinDist then gaussW α x - 1 else gaussW α x

/-- **Positive control (non-vacuity).** For `C = A` (`n = 1`, `latticeA`, `zeroV`), every `α`, `f = ctlF α` and
`T = 0`, all hypotheses of `minSep_ge_of_single_gaussian_eq` hold together. (The toy `f` is not the paper's
Schwartz function; this only shows the hypothesis bundle is satisfiable.) -/
theorem ctl_hyps_consistent_A (α : ℝ) :
    DeficitIdentity latticeA zeroV α (ctlF α) 0 ∧ Minorant α (ctlF α) ∧ FirstShellStrict α (ctlF α) ∧
      Summable (fun p : PairIdx latticeA zeroV =>
        gaussW α (pairDisp latticeA zeroV p) - ctlF α (pairDisp latticeA zeroV p)) ∧
      EPer latticeA zeroV α = EA α := by
  have hzero : ∀ p : PairIdx latticeA zeroV,
      gaussW α (pairDisp latticeA zeroV p) - ctlF α (pairDisp latticeA zeroV p) = 0 := by
    intro p
    have h := pairDist_A p
    have h' : ¬ ‖pairDisp latticeA zeroV p‖ < triMinDist := by
      rw [← pairDist_eq_norm]; exact not_lt.2 h
    simp [ctlF, h']
  have hE : EPer latticeA zeroV α = EA α := by simp [EPer, EA]
  refine ⟨?_, ?_, ?_, ?_, hE⟩
  · unfold DeficitIdentity
    rw [hE, funext hzero]
    simp
  · intro x _
    unfold ctlF
    split_ifs <;> linarith
  · intro x _ hx
    simp [ctlF, hx]
  · rw [funext hzero]
    exact summable_zero

/-- Sanity: the positive control indeed yields the conclusion for `A` (all distances `≥ triMinDist`). -/
theorem ctl_minSep_A (α : ℝ) : ∀ p : PairIdx latticeA zeroV, triMinDist ≤ pairDist latticeA zeroV p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ctl_hyps_consistent_A α
  exact minSep_ge_of_single_gaussian_eq latticeA zeroV α (ctlF α) 0 h1 h2 h3 le_rfl h4 h5

/-- **Negative control.** `f = G_α` is a minorant, but it is not first-shell strict: strictness is a genuine
extra input, and without it the deficit sum is identically `0` and carries no information on distances. -/
theorem ctl_gauss_not_firstShellStrict (α : ℝ) :
    Minorant α (gaussW α) ∧ ¬ FirstShellStrict α (gaussW α) := by
  refine ⟨fun _ _ => le_rfl, fun h => ?_⟩
  obtain ⟨p, hp⟩ := pairDist_A_attained
  have hd : 0 < triMinDist := Real.sqrt_pos.2 (by positivity)
  set x : Plane := (1 / 2 : ℝ) • pairDisp latticeA zeroV p
  have hp' : ‖pairDisp latticeA zeroV p‖ = triMinDist := hp
  have hx : ‖x‖ = triMinDist / 2 := by
    simp only [x, norm_smul, hp']
    norm_num
    ring
  have := h x (by rw [hx]; linarith) (by rw [hx]; linarith)
  exact lt_irrefl _ this

end TriangularPeriodic

#print axioms TriangularPeriodic.minSep_ge_of_single_gaussian_eq
#print axioms TriangularPeriodic.periodic_unique_single_gaussian
#print axioms TriangularPeriodic.periodic_unique_single_gaussian_upEnergy
#print axioms TriangularPeriodic.ctl_hyps_consistent_A
#print axioms TriangularPeriodic.ctl_minSep_A
#print axioms TriangularPeriodic.ctl_gauss_not_firstShellStrict
