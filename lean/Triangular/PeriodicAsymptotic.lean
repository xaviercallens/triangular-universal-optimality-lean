import Triangular.PeriodicEnergy

/-!
# D8a: the Gaussian decay rate of a periodic configuration is its squared minimum separation

For a `ℤ`-lattice `Λ` of the plane and translations `v : Fin n → Plane` (`n ≥ 1`), the nonzero pair displacements
`v i - v j + l` have a minimum norm `r > 0`, attained, and
`-(1/(π α)) · log ∑ exp(-π α ‖v i - v j + l‖²) → r²` as `α → ∞`
(Faulhuber–Petersen, arXiv:2611.06278, Lemma 3.1, [Tier L]; proved here from `gauss_sum_asymptotic`).
-/

namespace TriangularPeriodic

open Filter Topology Real Set Metric

variable (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- A discrete subgroup meets each ball in a finite set (as a set of lattice elements). -/
lemma lattice_norm_le_finite (R : ℝ) : {l : Λ | ‖(l : Plane)‖ ≤ R}.Finite := by
  have hc : IsClosed (Λ : Set Plane) := by
    have : DiscreteTopology Λ.toAddSubgroup := inferInstanceAs (DiscreteTopology Λ)
    exact Λ.toAddSubgroup.isClosed_of_discreteTopology
  have := Metric.finite_isBounded_inter_isClosed (DiscreteTopology.isDiscrete (s := (Λ : Set Plane)))
    (Metric.isBounded_closedBall (x := (0 : Plane)) (r := R)) hc
  refine (this.preimage_embedding (Function.Embedding.subtype _)).subset ?_
  intro l hl
  exact ⟨by simpa using hl, l.2⟩

/-- The index of nonzero pair displacements. -/
abbrev PairIdx {n : ℕ} (v : Fin n → Plane) : Type _ :=
  {p : (Fin n × Fin n) × Λ // (v p.1.1 - v p.1.2) + (p.2 : Plane) ≠ 0}

/-- Their norms. -/
noncomputable def pairDist {n : ℕ} (v : Fin n → Plane) (p : PairIdx Λ v) : ℝ :=
  ‖(v p.1.1.1 - v p.1.1.2) + (p.1.2 : Plane)‖

lemma pairDist_pos {n : ℕ} (v : Fin n → Plane) (p : PairIdx Λ v) : 0 < pairDist Λ v p :=
  norm_pos_iff.2 p.2

/-- Only finitely many displacements have norm at most `R`. -/
lemma pairDist_finite {n : ℕ} (v : Fin n → Plane) (R : ℝ) :
    {p : PairIdx Λ v | pairDist Λ v p ≤ R}.Finite := by
  set C : ℝ := ∑ ij : Fin n × Fin n, ‖v ij.1 - v ij.2‖
  have hC : ∀ ij : Fin n × Fin n, ‖v ij.1 - v ij.2‖ ≤ C :=
    fun ij => Finset.single_le_sum (f := fun ij : Fin n × Fin n => ‖v ij.1 - v ij.2‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ ij)
  have hfin : (((Set.univ : Set (Fin n × Fin n)) ×ˢ {l : Λ | ‖(l : Plane)‖ ≤ R + C}) :
      Set ((Fin n × Fin n) × Λ)).Finite :=
    (Set.toFinite _).prod (lattice_norm_le_finite Λ (R + C))
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  intro p hp
  refine ⟨Set.mem_univ _, ?_⟩
  have h1 : ‖(v p.1.1.1 - v p.1.1.2) + (p.1.2 : Plane)‖ ≤ R := hp
  have h2 := norm_sub_norm_le (p.1.2 : Plane) (-(v p.1.1.1 - v p.1.1.2))
  rw [sub_neg_eq_add, add_comm, norm_neg] at h2
  have := hC p.1.1
  show ‖(p.1.2 : Plane)‖ ≤ R + C
  linarith

/-- The lattice is nontrivial. -/
lemma exists_ne_zero_mem : ∃ l : Λ, (l : Plane) ≠ 0 := by
  by_contra h
  push Not at h
  have hspan : Submodule.span ℝ (Λ : Set Plane) = ⊤ := IsZLattice.span_top
  have hsub : (Λ : Set Plane) ⊆ {0} := fun x hx => by
    simpa using h ⟨x, hx⟩
  have : Submodule.span ℝ (Λ : Set Plane) ≤ ⊥ := by
    rw [Submodule.span_le]; simpa using hsub
  rw [hspan] at this
  exact (top_ne_bot (α := Submodule ℝ Plane)) (le_bot_iff.1 this)

/-- **Gaussian decay rate = squared minimum separation.** -/
theorem periodic_gaussian_asymptotic {n : ℕ} [NeZero n] (v : Fin n → Plane) :
    ∃ r : ℝ, 0 < r ∧ (∀ p : PairIdx Λ v, r ≤ pairDist Λ v p) ∧ (∃ p, pairDist Λ v p = r) ∧
      Tendsto (fun α : ℝ => -(1 / (π * α)) *
        Real.log (∑' p : PairIdx Λ v, Real.exp (-π * α * (pairDist Λ v p) ^ 2)))
        atTop (𝓝 (r ^ 2)) := by
  obtain ⟨l0, hl0⟩ := exists_ne_zero_mem Λ
  let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let p0 : PairIdx Λ v := ⟨((i0, i0), l0), by simpa using hl0⟩
  have hF := pairDist_finite Λ v (pairDist Λ v p0)
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image _ (pairDist Λ v) hF ⟨p0, show pairDist Λ v p0 ≤ pairDist Λ v p0 from le_refl _⟩
  have hall : ∀ p : PairIdx Λ v, pairDist Λ v a ≤ pairDist Λ v p := by
    intro p
    by_cases hp : pairDist Λ v p ≤ pairDist Λ v p0
    · exact hmin p hp
    · exact (ha : pairDist Λ v a ≤ pairDist Λ v p0).trans (not_le.1 hp).le
  have hs : Summable fun p : PairIdx Λ v => Real.exp (-π * (pairDist Λ v p) ^ 2) :=
    (summable_gauss_pairs Λ v).subtype _
  exact ⟨pairDist Λ v a, pairDist_pos Λ v a, hall, ⟨a, rfl⟩,
    gauss_sum_asymptotic (pairDist Λ v) _ (pairDist_pos Λ v a) hall ⟨a, rfl⟩ hs⟩

end TriangularPeriodic

#print axioms TriangularPeriodic.periodic_gaussian_asymptotic
