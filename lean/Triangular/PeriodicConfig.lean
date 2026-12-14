import Mathlib

/-!
# D8a: periodic configurations, local finiteness and positive minimum separation

`PeriodicConfig` : a finite union of cosets `v i + Λ` of a discrete additive subgroup `Λ` of the plane, with
pairwise distinct cosets. Proved here (no lattice basis needed):

* `PeriodicConfig.locallyFinite`: every closed ball meets the configuration in a finite set;
* `PeriodicConfig.exists_sep`: there is `r > 0` with `r ≤ dist x y` for all distinct points `x y` of the
  configuration.

Not here (needs cocompactness / covolume): density one, and the identification of upstream's `liminf` energy
with the coset sum. Faulhuber–Petersen (arXiv:2611.06278) is [Tier L]; nothing is assumed from it.
-/

namespace TriangularPeriodic

open Set Metric

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A periodic configuration: `n` cosets of a discrete subgroup `Λ`, pairwise distinct. -/
structure PeriodicConfig (n : ℕ) where
  Λ : AddSubgroup Plane
  discrete : DiscreteTopology Λ
  v : Fin n → Plane
  distinct : ∀ i j, v i - v j ∈ Λ → i = j

namespace PeriodicConfig

variable {n : ℕ} (P : PeriodicConfig n)

/-- The point set `⋃ i, v i + Λ`. -/
def carrier : Set Plane := ⋃ i, (fun l : Plane => P.v i + l) '' (P.Λ : Set Plane)

lemma mem_carrier {x : Plane} : x ∈ P.carrier ↔ ∃ i, ∃ l ∈ P.Λ, x = P.v i + l := by
  simp only [carrier, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨i, l, hl, rfl⟩; exact ⟨i, l, hl, rfl⟩
  · rintro ⟨i, l, hl, rfl⟩; exact ⟨i, l, hl, rfl⟩

/-- A discrete subgroup meets each closed ball in a finite set. -/
lemma lattice_ball_finite (R : ℝ) : ((P.Λ : Set Plane) ∩ closedBall 0 R).Finite := by
  have hd : DiscreteTopology (P.Λ : Set Plane) := P.discrete
  have hc : IsClosed (P.Λ : Set Plane) := by
    have := P.discrete
    exact AddSubgroup.isClosed_of_discreteTopology
  have := Metric.finite_isBounded_inter_isClosed (DiscreteTopology.isDiscrete (s := (P.Λ : Set Plane)))
    (Metric.isBounded_closedBall (x := (0 : Plane)) (r := R)) hc
  simpa [Set.inter_comm] using this

/-- A translate of the lattice meets each closed ball in a finite set. -/
lemma coset_ball_finite (c : Plane) (R : ℝ) :
    ((fun l : Plane => c + l) '' (P.Λ : Set Plane) ∩ closedBall 0 R).Finite := by
  have hfin := P.lattice_ball_finite (R + ‖c‖)
  refine (hfin.image (fun l : Plane => c + l)).subset ?_
  rintro x ⟨⟨l, hl, rfl⟩, hx⟩
  refine ⟨l, ⟨hl, ?_⟩, rfl⟩
  have h1 : ‖c + l‖ ≤ R := by simpa using hx
  have : ‖l‖ ≤ ‖c + l‖ + ‖c‖ := by
    calc ‖l‖ = ‖(c + l) - c‖ := by simp
      _ ≤ ‖c + l‖ + ‖c‖ := norm_sub_le _ _
  simpa using (by linarith : ‖l‖ ≤ R + ‖c‖)

/-- The configuration is locally finite. -/
theorem locallyFinite (R : ℝ) : (P.carrier ∩ closedBall 0 R).Finite := by
  have : P.carrier ∩ closedBall 0 R ⊆
      ⋃ i : Fin n, ((fun l : Plane => P.v i + l) '' (P.Λ : Set Plane) ∩ closedBall 0 R) := by
    intro x ⟨hx, hb⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨i, hi, hb⟩
  exact (Set.finite_iUnion fun i => P.coset_ball_finite (P.v i) R).subset this

/-- Differences of points of the configuration lie in a finite union of cosets. -/
private lemma diff_mem (x y : Plane) (hx : x ∈ P.carrier) (hy : y ∈ P.carrier) :
    ∃ i j : Fin n, x - y ∈ (fun l : Plane => (P.v i - P.v j) + l) '' (P.Λ : Set Plane) := by
  obtain ⟨i, l, hl, rfl⟩ := (P.mem_carrier).1 hx
  obtain ⟨j, m, hm, rfl⟩ := (P.mem_carrier).1 hy
  refine ⟨i, j, l - m, P.Λ.sub_mem hl hm, ?_⟩
  simp only
  abel

/-- **Positive minimum separation.** -/
theorem exists_sep : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ P.carrier, ∀ y ∈ P.carrier, x ≠ y → r ≤ dist x y := by
  -- finite set of short nonzero difference vectors
  let S : Set Plane :=
    (⋃ p : Fin n × Fin n,
      ((fun l : Plane => (P.v p.1 - P.v p.2) + l) '' (P.Λ : Set Plane) ∩ closedBall 0 1)) \ {0}
  have hU : (⋃ p : Fin n × Fin n,
      ((fun l : Plane => (P.v p.1 - P.v p.2) + l) '' (P.Λ : Set Plane) ∩ closedBall 0 1)).Finite :=
    Set.finite_iUnion fun p => P.coset_ball_finite (P.v p.1 - P.v p.2) 1
  have hS : S.Finite := hU.sdiff
  -- a positive lower bound for the norms of a finite set of nonzero vectors
  have hlow : ∀ T : Set Plane, T.Finite → (∀ s ∈ T, s ≠ 0) → ∃ r : ℝ, 0 < r ∧ ∀ s ∈ T, r ≤ ‖s‖ := by
    intro T hT
    induction T, hT using Set.Finite.induction_on with
    | empty => intro _; exact ⟨1, one_pos, by simp⟩
    | @insert a T haT hTfin ih =>
      intro hne
      obtain ⟨r, hr, hall⟩ := ih (fun s hs => hne s (Set.mem_insert_of_mem _ hs))
      have ha : 0 < ‖a‖ := norm_pos_iff.2 (hne a (Set.mem_insert _ _))
      refine ⟨min r ‖a‖, lt_min hr ha, ?_⟩
      intro s hs
      rcases hs with rfl | hs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hall s hs)
  obtain ⟨r, hr, hall⟩ := hlow S hS (fun s hs => hs.2)
  refine ⟨min r 1, lt_min hr one_pos, ?_⟩
  intro x hx y hy hxy
  by_cases h1 : 1 ≤ dist x y
  · exact (min_le_right _ _).trans h1
  · push Not at h1
    obtain ⟨i, j, hmem⟩ := P.diff_mem x y hx hy
    have hmem' : x - y ∈ S := by
      refine ⟨Set.mem_iUnion.2 ⟨(i, j), hmem, ?_⟩, ?_⟩
      · simpa [dist_eq_norm] using h1.le
      · simpa [sub_eq_zero] using hxy
    have := hall _ hmem'
    simpa [dist_eq_norm] using (min_le_left r 1).trans this

end PeriodicConfig

end TriangularPeriodic

#print axioms TriangularPeriodic.PeriodicConfig.locallyFinite
#print axioms TriangularPeriodic.PeriodicConfig.exists_sep
