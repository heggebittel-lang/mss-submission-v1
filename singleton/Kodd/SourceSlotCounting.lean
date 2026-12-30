import Kodd.HeadUpdate
import Kodd.DictionaryCounting

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : Nat}

noncomputable def outsideStars (D : Data n F) (st : Star n F) : List (Star n F) := by
  classical
  exact D.stars.filter (fun s => decide (s ≠ st))

noncomputable def outsideSourceRows (D : Data n F) (st : Star n F) : List (Row n F) :=
  (outsideStars D st).flatMap fun s => s.knots.flatMap Knot.sources

noncomputable def outsideSources (D : Data n F) (st : Star n F) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => (basisRow i : Row n F) ∈ outsideSourceRows D st)

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] in
theorem mem_outsideSourceRows (D : Data n F) (st : Star n F) (c : Row n F) :
    c ∈ outsideSourceRows D st ↔
      ∃ s ∈ D.stars, s ≠ st ∧ ∃ k ∈ s.knots, c ∈ k.sources := by
  classical
  simp [outsideSourceRows, outsideStars, and_assoc]

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] in
theorem outsideSourceRows_length (D : Data n F) (st : Star n F) :
    (outsideSourceRows D st).length = (Data.mk (outsideStars D st)).queryCount := by
  simp [outsideSourceRows, Data.queryCount, List.length_flatMap]
  rfl

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] in
theorem outsideSourceRows_length_eq_sub (D : Data n F) (st : Star n F)
    (hnd : D.stars.Nodup) (hst : st ∈ D.stars) :
    (outsideSourceRows D st).length = D.queryCount-st.queryCount := by
  classical
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hst
  rw [hsplit, List.nodup_append'] at hnd
  have hpre : st ∉ pre := by
    intro hmem
    exact List.disjoint_left.mp hnd.2.2 hmem (by simp)
  have hpost : st ∉ post := (List.nodup_cons.mp hnd.2.1).1
  have hprefilter : pre.filter (fun s => decide (s ≠ st)) = pre := by
    apply List.filter_eq_self.mpr
    intro s hs
    simpa using (show s ≠ st from fun h => hpre (h ▸ hs))
  have hpostfilter : post.filter (fun s => decide (s ≠ st)) = post := by
    apply List.filter_eq_self.mpr
    intro s hs
    simpa using (show s ≠ st from fun h => hpost (h ▸ hs))
  have hout : outsideStars D st = pre ++ post := by
    unfold outsideStars
    rw [hsplit, List.filter_append, hprefilter, List.filter_cons]
    have ht : decide (st ≠ st) = false := by simp
    rw [ht]
    change pre ++ post.filter (fun s => decide (s ≠ st)) = pre ++ post
    rw [hpostfilter]
  rw [outsideSourceRows_length, hout]
  have hsum : D.queryCount = st.queryCount + (Data.mk (pre ++ post)).queryCount := by
    simp only [Data.queryCount, hsplit, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons]
    omega
  omega

omit [IsStrictOrderedRing F] in
theorem mem_outsideSources (D : Data n F) (st : Star n F) (i : Fin n) :
    i ∈ outsideSources D st ↔ (basisRow i : Row n F) ∈ outsideSourceRows D st := by
  classical
  simp [outsideSources]

theorem actualSourceUsedOutside_iff (D : Data n F) (st : Star n F) (i : Fin n)
    (hsingle : ∀ c ∈ outsideSourceRows D st, ∃ j : Fin n, c = basisRow j) :
    actualSourceUsedOutside D st i ↔ i ∈ outsideSources D st := by
  constructor
  · rintro ⟨s, hs, hne, k, hk, c, hc, hnonzero⟩
    have hrow := (mem_outsideSourceRows D st c).mpr ⟨s, hs, hne, k, hk, hc⟩
    obtain ⟨j, rfl⟩ := hsingle c hrow
    have hij : i = j := by
      by_contra hn
      simp [basisRow, hn] at hnonzero
    subst j
    exact (mem_outsideSources D st i).mpr hrow
  · intro hi
    obtain ⟨s, hs, hne, k, hk, hc⟩ := (mem_outsideSourceRows D st (basisRow i)).mp
      ((mem_outsideSources D st i).mp hi)
    exact ⟨s, hs, hne, k, hk, basisRow i, hc, by simp [basisRow]⟩

theorem outsideSources_card_le (D : Data n F) (st : Star n F) :
    (outsideSources D st).card ≤ (outsideSourceRows D st).length := by
  classical
  have hsub : (outsideSources D st).image (basisRow (F := F)) ⊆
      (outsideSourceRows D st).toFinset := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    exact List.mem_toFinset.mpr ((mem_outsideSources D st i).mp hi)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ basisRow_injective] at hc
  exact hc.trans (List.toFinset_card_le _)

theorem outsideSources_card_eq_distinct_rows (D : Data n F) (st : Star n F)
    (hsingle : ∀ c ∈ outsideSourceRows D st, ∃ j : Fin n, c = basisRow j) :
    (outsideSources D st).card = (outsideSourceRows D st).toFinset.card := by
  classical
  have heq : (outsideSources D st).image (basisRow (F := F)) =
      (outsideSourceRows D st).toFinset := by
    apply Finset.Subset.antisymm
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      exact List.mem_toFinset.mpr ((mem_outsideSources D st i).mp hi)
    · intro c hc
      have hmem := List.mem_toFinset.mp hc
      obtain ⟨j, rfl⟩ := hsingle c hmem
      exact Finset.mem_image.mpr ⟨j, (mem_outsideSources D st j).mpr hmem, rfl⟩
  rw [← heq, Finset.card_image_of_injective _ basisRow_injective]

/-- If forced distinct sources exhaust physical query slots, all outside
    sources are exactly those forced attributes and no source query repeats. -/
theorem source_slots_saturated (D : Data n F) (st : Star n F) (forced : Finset (Fin n))
    (hsingle : ∀ c ∈ outsideSourceRows D st, ∃ j : Fin n, c = basisRow j)
    (hforced : forced ⊆ outsideSources D st)
    (hcount : (outsideSourceRows D st).length = forced.card) :
    outsideSources D st = forced ∧ (outsideSourceRows D st).Nodup := by
  classical
  have hupper := outsideSources_card_le D st
  have hlower := Finset.card_le_card hforced
  have hcard : (outsideSources D st).card = forced.card := by omega
  have heq := Finset.eq_of_subset_of_card_le hforced hcard.le
  refine ⟨heq.symm, ?_⟩
  have hdistinct := outsideSources_card_eq_distinct_rows D st hsingle
  have hcardrows : (outsideSourceRows D st).toFinset.card = (outsideSourceRows D st).length := by
    omega
  exact (Multiset.toFinset_card_eq_card_iff_nodup
    (m := (outsideSourceRows D st : Multiset (Row n F)))).mp hcardrows

end Kodd
