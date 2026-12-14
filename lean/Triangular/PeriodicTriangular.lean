import Triangular.PeriodicAsymptotic
import OAI.Analysis.Triangular.Basic

/-!
# D8a: positive control — the triangular lattice `A` is a periodic configuration with minimum separation `√(2/√3)`

* `ofZLattice`: a `ℤ`-lattice with distinct cosets gives a `PeriodicConfig` (link to `IsZLattice`).
* `latticeA`: the `ℤ`-span of `triangularPoint (1,0)`, `triangularPoint (0,1)`, a `ℤ`-lattice of the plane,
  whose underlying set is upstream's `A`.
* `triangular_decay_rate`: the Gaussian decay rate of `A` is `2/√3 = triMinDist ^ 2`.
-/

namespace TriangularPeriodic

open Filter Topology Real Set
open OAI.AtomicTriangular (triangularPoint A b)

/-- Minimum distance of the triangular lattice `A`. -/
noncomputable def triMinDist : ℝ := Real.sqrt (2 / Real.sqrt 3)

/-! ## Link between `IsZLattice` and `PeriodicConfig` -/

/-- A `ℤ`-lattice together with pairwise distinct cosets is a `PeriodicConfig`. -/
def ofZLattice {n : ℕ} (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (v : Fin n → Plane)
    (hv : ∀ i j, v i - v j ∈ Λ → i = j) : PeriodicConfig n where
  Λ := Λ.toAddSubgroup
  discrete := inferInstanceAs (DiscreteTopology Λ)
  v := v
  distinct := hv

/-! ## The triangular lattice -/

lemma b_pos' : 0 < b := by unfold b; positivity

lemma b_sq' : b ^ 2 = 3 / 4 := by
  unfold b
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma norm_sq_tp (j k : ℤ) :
    ‖triangularPoint (j, k)‖ ^ 2 = (1 / b) * ((j : ℝ) ^ 2 + (j : ℝ) * k + (k : ℝ) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [triangularPoint, Fin.sum_univ_two, PiLp.smul_apply, PiLp.add_apply, EuclideanSpace.single_apply,
    smul_eq_mul]
  norm_num
  have hb := b_pos'
  have hsb : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb.le
  have hb2 := b_sq'
  field_simp
  rw [hsb, hb2]
  ring

lemma tp_add_smul (j k : ℤ) :
    triangularPoint (j, k) = (j : ℝ) • triangularPoint (1, 0) + (k : ℝ) • triangularPoint (0, 1) := by
  ext i
  fin_cases i <;> simp [triangularPoint] <;> ring

lemma tp_lin_indep : LinearIndependent ℝ ![triangularPoint (1, 0), triangularPoint (0, 1)] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hb := b_pos'
  have hbs : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have h0 := congrArg (fun x : Plane => x 0) h
  have h1 := congrArg (fun x : Plane => x 1) h
  simp [triangularPoint] at h0 h1
  have ht : t = 0 := by
    rcases h1 with h1 | h1 | h1
    · exact h1
    · exact absurd h1 hbs.ne'
    · exact absurd h1 hb.ne'
  subst ht
  have hinv : (Real.sqrt b)⁻¹ ≠ 0 := inv_ne_zero hbs.ne'
  have h2 : s * (Real.sqrt b)⁻¹ = 0 := by simpa using h0
  exact ⟨(mul_eq_zero.1 h2).resolve_right hinv, rfl⟩

/-- The basis of the plane given by two generators of `A`. -/
noncomputable def basisA : Module.Basis (Fin 2) ℝ Plane :=
  basisOfLinearIndependentOfCardEqFinrank tp_lin_indep (by simp [finrank_euclideanSpace])

lemma basisA_apply (i : Fin 2) : basisA i = ![triangularPoint (1, 0), triangularPoint (0, 1)] i := by
  simp [basisA]

/-- The `ℤ`-span of the two generators. -/
noncomputable def latticeA : Submodule ℤ Plane := Submodule.span ℤ (Set.range basisA)

instance : DiscreteTopology latticeA := by
  unfold latticeA; infer_instance

instance : IsZLattice ℝ latticeA := by
  unfold latticeA; infer_instance

lemma mem_latticeA {x : Plane} : x ∈ latticeA ↔ x ∈ A := by
  unfold latticeA
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨(c 0, c 1), ?_⟩
    rw [tp_add_smul]
    simp [Fin.sum_univ_two, basisA_apply, ← Int.cast_smul_eq_zsmul ℝ]
  · rintro ⟨⟨j, k⟩, rfl⟩
    refine ⟨![j, k], ?_⟩
    rw [tp_add_smul]
    simp [Fin.sum_univ_two, basisA_apply, ← Int.cast_smul_eq_zsmul ℝ]

lemma sq_form_ge_one (j k : ℤ) (h : (j, k) ≠ (0, 0)) : (1 : ℤ) ≤ j ^ 2 + j * k + k ^ 2 := by
  by_cases hk : k = 0
  · subst hk
    have : j ≠ 0 := fun hj => h (by simp [hj])
    have : 1 ≤ j ^ 2 := by nlinarith [sq_pos_of_ne_zero this]
    simpa using this
  · have : 1 ≤ k ^ 2 := by nlinarith [sq_pos_of_ne_zero hk]
    nlinarith [sq_nonneg (2 * j + k)]

lemma triMinDist_sq : triMinDist ^ 2 = 2 / Real.sqrt 3 := by
  unfold triMinDist
  rw [Real.sq_sqrt (by positivity)]

lemma inv_b : 1 / b = 2 / Real.sqrt 3 := by
  unfold b
  field_simp

/-- The single-coset configuration `A`. -/
noncomputable def periodicA : PeriodicConfig 1 :=
  ofZLattice latticeA (fun _ => 0) (fun i j _ => Subsingleton.elim i j)

lemma periodicA_carrier : periodicA.carrier = A := by
  ext x
  rw [PeriodicConfig.mem_carrier]
  have hv : ∀ i, periodicA.v i = 0 := fun _ => rfl
  constructor
  · rintro ⟨i, l, hl, rfl⟩
    have : l ∈ latticeA := hl
    rw [hv, zero_add]
    exact mem_latticeA.1 this
  · intro hx
    exact ⟨0, x, (mem_latticeA.2 hx : x ∈ latticeA), by rw [hv, zero_add]⟩

/-- Every nonzero displacement of `A` has norm at least `triMinDist`, and the value is attained. -/
lemma pairDist_A (p : PairIdx latticeA (fun _ : Fin 1 => (0 : Plane))) :
    triMinDist ≤ pairDist latticeA _ p := by
  obtain ⟨⟨_, l⟩, hp⟩ := p
  have hl : (l : Plane) ∈ A := mem_latticeA.1 l.2
  obtain ⟨⟨j, k⟩, hjk⟩ := hl
  have hne : (j, k) ≠ (0, 0) := by
    rintro h
    apply hp
    simp only [sub_self, zero_add]
    rw [← hjk, h, tp_add_smul]
    simp
  have hq := sq_form_ge_one j k hne
  have hq' : (1 : ℝ) ≤ (j : ℝ) ^ 2 + j * k + k ^ 2 := by exact_mod_cast hq
  have hbpos := b_pos'
  have hsq : triMinDist ^ 2 ≤ ‖(l : Plane)‖ ^ 2 := by
    rw [← hjk, norm_sq_tp, triMinDist_sq, ← inv_b]
    have : 0 < 1 / b := by positivity
    nlinarith
  have : triMinDist ≤ ‖(l : Plane)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    exact hsq
  simpa [pairDist] using this

lemma pairDist_A_attained :
    ∃ p : PairIdx latticeA (fun _ : Fin 1 => (0 : Plane)), pairDist latticeA _ p = triMinDist := by
  have hmem : triangularPoint (1, 0) ∈ latticeA := mem_latticeA.2 ⟨(1, 0), rfl⟩
  have hne : triangularPoint (1, 0) ≠ 0 := by
    intro h
    have := norm_sq_tp 1 0
    rw [h] at this
    simp at this
    have hb := b_pos'
    have : (0 : ℝ) < 1 / b := by positivity
    linarith
  refine ⟨⟨((0, 0), ⟨triangularPoint (1, 0), hmem⟩), by simpa using hne⟩, ?_⟩
  have h := norm_sq_tp 1 0
  simp only [pairDist, sub_self, zero_add]
  have : ‖triangularPoint (1, 0)‖ ^ 2 = triMinDist ^ 2 := by
    rw [h, triMinDist_sq, ← inv_b]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 this

/-- **Positive control.** The Gaussian decay rate of `A` is `triMinDist ^ 2 = 2 / √3`. -/
theorem triangular_decay_rate :
    Tendsto (fun α : ℝ => -(1 / (π * α)) *
      Real.log (∑' p : PairIdx latticeA (fun _ : Fin 1 => (0 : Plane)),
        Real.exp (-π * α * (pairDist latticeA _ p) ^ 2))) atTop (𝓝 (triMinDist ^ 2)) := by
  obtain ⟨r, hr, hall, ⟨pr, hpr⟩, hlim⟩ :=
    periodic_gaussian_asymptotic latticeA (fun _ : Fin 1 => (0 : Plane))
  obtain ⟨pd, hpd⟩ := pairDist_A_attained
  have h1 : r ≤ triMinDist := hpd ▸ hall pd
  have h2 : triMinDist ≤ r := hpr ▸ pairDist_A pr
  rwa [le_antisymm h1 h2] at hlim

end TriangularPeriodic

#print axioms TriangularPeriodic.triangular_decay_rate
#print axioms TriangularPeriodic.periodicA_carrier
#print axioms TriangularPeriodic.mem_latticeA
