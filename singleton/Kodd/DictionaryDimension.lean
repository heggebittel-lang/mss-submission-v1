import Kodd.Saturation
import Mathlib.Data.List.Nodup

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : Nat}

def Star.queryCount (st : Star n F) : Nat := (st.knots.map fun k => k.sources.length).sum

def Data.queryCount (D : Data n F) : Nat := (D.stars.map Star.queryCount).sum

def nonemptyKnots (D : Data n F) : Prop :=
  ∀ st ∈ D.stars, ∀ k ∈ st.knots, k.sources ≠ []

omit [Field F] [IsStrictOrderedRing F] in
theorem increasingFrom_all_lt (a : F) (xs : List F) (h : increasingFrom a xs) :
    ∀ x ∈ xs, a < x := by
  induction xs generalizing a with
  | nil => simp
  | cons y ys ih =>
    intro x hx
    rcases List.mem_cons.mp hx with hxy | hx
    · simpa [hxy] using h.1
    · exact h.1.trans (ih y h.2 x hx)

omit [Field F] [IsStrictOrderedRing F] in
theorem increasingFrom_pairwise (a : F) (xs : List F) (h : increasingFrom a xs) :
    xs.Pairwise (· < ·) := by
  induction xs generalizing a with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    exact List.pairwise_cons.mpr ⟨increasingFrom_all_lt x xs h.2, ih x h.2⟩

omit [IsStrictOrderedRing F] in
theorem representative_rows_nodup (st : Star n F) (α : Row n F)
    (h : increasingFrom 0 (gainValues st α)) :
    (st.knots.map Knot.rep).Nodup := by
  have hp := increasingFrom_pairwise 0 (gainValues st α) h
  have hp' : (st.knots.map Knot.rep).Pairwise
      (fun r s => rowEval r α < rowEval s α) := by
    simpa only [gainValues, List.pairwise_map] using hp
  exact hp'.imp (fun {r s} hlt heq => by simp only [heq, lt_self_iff_false] at hlt)

omit [IsStrictOrderedRing F] in
theorem depth_le_dictionary_card (st : Star n F) (α : Row n F)
    (h : increasingFrom 0 (gainValues st α)) (C : Finset (Row n F))
    (hC : ∀ k ∈ st.knots, k.rep ∈ C) : st.knots.length ≤ C.card := by
  classical
  have hnd := representative_rows_nodup st α h
  calc
    st.knots.length = (st.knots.map Knot.rep).toFinset.card := by
      simpa only [List.length_map] using (List.toFinset_card_of_nodup hnd).symm
    _ ≤ C.card := Finset.card_le_card (by
      intro r hr
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
      exact hC k hk)

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] in
theorem depth_le_physical_count (st : Star n F)
    (hne : ∀ k ∈ st.knots, k.sources ≠ []) : st.knots.length ≤ st.queryCount := by
  have h : ∀ ks : List (Knot n F), (∀ k ∈ ks, k.sources ≠ []) →
      ks.length ≤ (ks.map fun k => k.sources.length).sum := by
    intro ks
    induction ks with
    | nil => simp
    | cons k ks ih =>
      intro hk
      have hkpos : 0 < k.sources.length := List.length_pos_iff.mpr (hk k (by simp))
      have ht := ih (fun c hc => hk c (by simp [hc]))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  exact h st.knots hne

theorem member_cost_le_sum {A : Type*} (xs : List A) (f : A → Nat) (a : A) (ha : a ∈ xs) :
    f a ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with hab | hab
    · subst a
      simp only [List.map_cons, List.sum_cons]
      omega
    · have h := ih hab
      simp only [List.map_cons, List.sum_cons]
      omega

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] in
theorem star_depth_le_total_count (D : Data n F) (hne : nonemptyKnots D)
    (st : Star n F) (hst : st ∈ D.stars) : st.knots.length ≤ D.queryCount :=
  (depth_le_physical_count st (hne st hst)).trans
    (member_cost_le_sum D.stars Star.queryCount st hst)

omit [IsStrictOrderedRing F] in
theorem fixed_dictionary_dimension (D : Data n F) (τ : Ori) (K : Nat)
    (C : Star n F → Finset (Row n F)) (hC : ∀ st ∈ D.stars, ∀ k ∈ st.knots, k.rep ∈ C st)
    (hne : nonemptyKnots D)
    (hh : ∃ α, fixedAt D τ (K+1) α) (hl : ¬∃ α, fixedAt D τ K α) :
    ∃ st ∈ D.stars, K+2 ≤ st.knots.length ∧ K+2 ≤ (C st).card ∧ K+2 ≤ D.queryCount := by
  obtain ⟨st, hst, hd⟩ := fixed_separator_has_deep_star D τ K hh hl
  obtain ⟨α, hα⟩ := hh
  exact ⟨st, hst, hd, hd.trans (depth_le_dictionary_card st α (hα.1.2 st hst).2
    (C st) (hC st hst)), hd.trans (star_depth_le_total_count D hne st hst)⟩

omit [IsStrictOrderedRing F] in
theorem common_dictionary_dimension (D : Data n F) (K : Nat)
    (C : Star n F → Finset (Row n F)) (hC : ∀ st ∈ D.stars, ∀ k ∈ st.knots, k.rep ∈ C st)
    (hne : nonemptyKnots D)
    (hh : ∃ α, commonAt D (K+1) α) (hl : ¬∃ α, commonAt D K α) :
    ∃ st ∈ D.stars, K+2 ≤ st.knots.length ∧ K+2 ≤ (C st).card ∧ K+2 ≤ D.queryCount := by
  obtain ⟨st, hst, hd⟩ := common_separator_has_deep_star D K hh hl
  obtain ⟨α, hα⟩ := hh
  have hb : base D α := hα.elim And.left And.left
  exact ⟨st, hst, hd, hd.trans (depth_le_dictionary_card st α (hb.2 st hst).2
    (C st) (hC st hst)), hd.trans (star_depth_le_total_count D hne st hst)⟩

omit [IsStrictOrderedRing F] in
theorem free_dictionary_dimension (D : Data n F) (K : Nat)
    (C : Star n F → Finset (Row n F)) (hC : ∀ st ∈ D.stars, ∀ k ∈ st.knots, k.rep ∈ C st)
    (hne : nonemptyKnots D)
    (hh : ∃ α, freeAt D (K+1) α) (hl : ¬∃ α, freeAt D K α) :
    ∃ st ∈ D.stars, K+2 ≤ st.knots.length ∧ K+2 ≤ (C st).card ∧ K+2 ≤ D.queryCount := by
  obtain ⟨st, hst, hd⟩ := free_separator_has_deep_star D K hh hl
  obtain ⟨α, hα⟩ := hh
  exact ⟨st, hst, hd, hd.trans (depth_le_dictionary_card st α (hα.1.2 st hst).2
    (C st) (hC st hst)), hd.trans (star_depth_le_total_count D hne st hst)⟩

end Kodd
