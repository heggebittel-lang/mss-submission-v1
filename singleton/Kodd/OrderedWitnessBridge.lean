import Kodd.OrderedCriticalRoles
import Kodd.AffineEscape

set_option autoImplicit false

namespace Kodd.OrderedReport

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-! Ordered-field counterparts of the normalized report interfaces. -/

theorem ordered_fixedAt {n : ℕ} (D : Dataset n F) (τ : Ori) (K : ℕ) (α : Row n F) :
    fixedAt D.toData τ K α ↔ BaseFeasible D α ∧
      ∀ st ∈ D.stars, reversalAtMost τ K (curvatureDiffs α st) := by
  simp only [fixedAt,base_iff]
  simp only [Dataset.toData,List.forall_mem_map,curvature_eq]

omit [IsStrictOrderedRing F] in
theorem ordered_commonClass_iff {n : ℕ} (D : Dataset n F) (K : ℕ) :
    D.CommonFits K ↔ ∃ α : Row n F, commonAt D.toData K α := Iff.rfl

omit [IsStrictOrderedRing F] in
theorem source_attribute_unique_knot {n : ℕ} (u : StarSpec n F) {k l : KnotClass n F}
    {i : Fin n} (hk : k ∈ u.knots) (hl : l ∈ u.knots) (hi : i ∈ k.sources)
    (hj : i ∈ l.sources) : k = l := by
  by_contra hne
  let _ : Std.Symm (fun a b : KnotClass n F => Disjoint a.sources b.sources) :=
    ⟨fun _ _ h => h.symm⟩
  exact Finset.disjoint_left.mp (u.source_disjoint.forall hk hl hne) hi hj

section


variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}

omit [IsStrictOrderedRing F] in
theorem oddMovement_of_parts (τ : Ori) (α β : Row n F) (ks : List (Knot n F))
    (hodd : ∀ k ∈ everyOther ks, directionNonnegative τ (rowEval k.rep α-rowEval k.rep β))
    (heven : ∀ k ∈ everyOther ks.tail, rowEval k.rep β = rowEval k.rep α) :
    oddMovement τ α β ks := by
  cases ks with
  | nil => trivial
  | cons k rest =>
    cases rest with
    | nil => exact hodd k (by simp [everyOther])
    | cons c tail =>
      refine ⟨hodd k (by simp [everyOther]), heven c (by simp [everyOther_cons]), ?_⟩
      apply oddMovement_of_parts τ α β tail
      · intro q hq
        exact hodd q (by simp only [everyOther]; exact List.mem_cons_of_mem _ hq)
      · intro q hq
        apply heven q
        simp only [List.tail_cons, everyOther_cons]
        exact List.mem_cons_of_mem _ hq
termination_by ks.length

theorem singleton_direction_inequality (τ : Ori) (s z c : F) (hc : 0 < c)
    (h : compatibleEntry (s/c-z) τ) : directionNonnegative τ (s-c*z) := by
  cases τ with
  | plus =>
    have hh : z ≤ s/c := sub_nonneg.mp h
    have hm := (le_div_iff₀ hc).mp hh
    dsimp [directionNonnegative]
    nlinarith
  | minus =>
    have hh : s/c ≤ z := sub_nonpos.mp h
    have hm := (div_le_iff₀ hc).mp hh
    dsimp [directionNonnegative]
    nlinarith

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem zeroHead_of_first_knot (st : Star n F) (α : Row n F) (f : Knot n F)
    (ks : List (Knot n F)) (hk : st.knots = f::ks)
    (hz : rowEval f.rep α/f.threshold-α st.target = 0) : zeroHead (curvature st α) := by
  simp only [curvature, hk, secantsFrom, differences, sub_zero, hz]
  exact Or.inr ⟨_, rfl⟩

theorem ordered_threshold_order (st : StarSpec n F) :
    increasingFrom 0 ((StarSpec.toStar st).knots.map Knot.threshold) := by
  apply (increasingFrom_iff _ _).mpr
  constructor
  · intro b hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hk
    exact q.threshold_pos
  · simpa only [StarSpec.toStar, List.map_map, Function.comp_def, KnotClass.toKnot, List.pairwise_map]
      using st.threshold_strict

omit [IsStrictOrderedRing F] in
theorem ordered_ties_of_singletons (st : StarSpec n F) (α : Fin n → F)
    (hs : ∀ k ∈ st.knots, k.sources = {k.rep}) : ties (StarSpec.toStar st) α := by
  rw [exact_ties]
  intro k hk i hi
  have heq : i = k.rep := by simpa only [hs k hk, Finset.mem_singleton] using hi
  rw [heq]

omit [IsStrictOrderedRing F] in
theorem ordered_singleton_gain_order (u : StarSpec n F) (α : Fin n → F)
    (hQ : u.queryCount = 1) (hp : ∀ i, 0 < α i) :
    increasingFrom 0 (gainValues (StarSpec.toStar u) α) := by
  obtain ⟨k, hk, _⟩ := one_query_singleton u hQ
  simpa only [ordered_gains, hk, List.map_cons, List.map_nil, increasingFrom, and_true] using hp k.rep

end

end Kodd.OrderedReport
