import Kodd.OrderedCompressionSlopes

set_option autoImplicit false

namespace Kodd.OrderedReport

variable {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

omit [IsStrictOrderedRing F] in
theorem queryCount_split (D : Dataset n F) (st : StarSpec n F)
    (pre post : List (StarSpec n F)) (h : D.stars = pre ++ st :: post) :
    D.queryCount = st.queryCount + ((pre ++ post).map StarSpec.queryCount).sum := by
  simp only [Dataset.queryCount,h,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

omit [IsStrictOrderedRing F] in
theorem other_star_mem_rest {st t : StarSpec n F} {pre post : List (StarSpec n F)}
    (h : t ∈ pre ++ st :: post) (hne : t ≠ st) : t ∈ pre ++ post := by
  simpa only [List.mem_append,List.mem_cons,hne,false_or] using h

omit [IsStrictOrderedRing F] in
theorem star_depth_le_count (st : StarSpec n F) : st.knots.length ≤ st.queryCount := by
  unfold StarSpec.queryCount
  induction st.knots with
  | nil => simp
  | cons k ks ih =>
    have hp := Finset.card_pos.mpr ⟨k.rep,k.rep_mem⟩
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem list_count_mem_le_sum (xs : List ℕ) {c : ℕ} (hc : c ∈ xs) : c ≤ xs.sum := by
  induction xs with
  | nil => simp at hc
  | cons x xs ih =>
    rcases List.mem_cons.mp hc with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

omit [IsStrictOrderedRing F] in
theorem outside_depth_le_count (D : Dataset n F) (st u : StarSpec n F)
    (hst : st ∈ D.stars) (hu : u ∈ D.stars) (hne : u ≠ st) :
    u.knots.length ≤ D.queryCount-st.queryCount := by
  obtain ⟨pre,post,hs⟩ := List.mem_iff_append.mp hst
  have h := queryCount_split D st pre post hs
  have hm := other_star_mem_rest (hs ▸ hu) hne
  have hc := list_count_mem_le_sum _ (List.mem_map.mpr ⟨u,hm,rfl⟩ :
    u.queryCount ∈ (pre ++ post).map StarSpec.queryCount)
  have hd := star_depth_le_count u
  omega

def knotEndpoints (j : Fin n) : List (KnotClass n F) → Finset (Fin n)
  | [] => ∅
  | k :: ks => insert j k.sources ∪ knotEndpoints j ks

def endpoints : List (StarSpec n F) → Finset (Fin n)
  | [] => ∅
  | st :: sts => knotEndpoints st.target st.knots ∪ endpoints sts

omit [IsStrictOrderedRing F] in
private theorem mem_knotEndpoints {j i : Fin n} {ks : List (KnotClass n F)} :
    i ∈ knotEndpoints j ks ↔ (i = j ∧ ks ≠ []) ∨ ∃ k ∈ ks, i ∈ k.sources := by
  induction ks with
  | nil => simp [knotEndpoints]
  | cons k ks ih =>
    simp only [knotEndpoints,Finset.mem_union,Finset.mem_insert,ih,
      List.mem_cons,exists_eq_or_imp]
    tauto

omit [IsStrictOrderedRing F] in
private theorem mem_endpoints {ts : List (StarSpec n F)} {i : Fin n} :
    i ∈ endpoints ts ↔ ∃ t ∈ ts, StarUses t i := by
  induction ts with
  | nil => simp [endpoints]
  | cons t ts ih =>
    simp only [endpoints,Finset.mem_union,mem_knotEndpoints,ih,List.mem_cons,exists_eq_or_imp,StarUses]

omit [IsStrictOrderedRing F] in
private theorem card_knotEndpoints (j : Fin n) (ks : List (KnotClass n F)) :
    (knotEndpoints j ks).card ≤ (ks.map fun k => k.sources.card).sum + if ks = [] then 0 else 1 := by
  induction ks with
  | nil => simp [knotEndpoints]
  | cons k ks ih =>
    by_cases hk : ks = []
    · subst ks
      simpa [knotEndpoints] using Finset.card_insert_le j k.sources
    · have hj : j ∈ knotEndpoints j ks := mem_knotEndpoints.mpr (Or.inl ⟨rfl,hk⟩)
      have he : knotEndpoints j (k::ks) = k.sources ∪ knotEndpoints j ks := by
        ext i
        simp only [knotEndpoints,Finset.mem_union,Finset.mem_insert]
        constructor
        · rintro ((rfl | hi) | hi)
          · exact Or.inr hj
          · exact Or.inl hi
          · exact Or.inr hi
        · tauto
      rw [he]
      have h := Finset.card_union_le k.sources (knotEndpoints j ks)
      simp only [List.map_cons,List.sum_cons,List.cons_ne_nil,if_false]
      simp only [if_neg hk] at ih
      omega

noncomputable def activeStarCount (ts : List (StarSpec n F)) : ℕ := by
  classical
  exact (ts.filter fun st => decide (st.knots ≠ [])).length

omit [IsStrictOrderedRing F] in
private theorem endpoint_card (ts : List (StarSpec n F)) :
    (endpoints ts).card ≤ (ts.map StarSpec.queryCount).sum + activeStarCount ts := by
  classical
  induction ts with
  | nil => simp [endpoints,activeStarCount]
  | cons t ts ih =>
    have h := Finset.card_union_le (knotEndpoints t.target t.knots) (endpoints ts)
    have hk := card_knotEndpoints t.target t.knots
    change (knotEndpoints t.target t.knots).card ≤ t.queryCount + _ at hk
    by_cases ht : t.knots = []
    · have hT : t.queryCount = 0 := by simp [StarSpec.queryCount,ht]
      have hS : activeStarCount (t::ts) = activeStarCount ts := by simp [activeStarCount,ht]
      simpa [endpoints,ht,knotEndpoints,hS,hT] using ih
    · simp only [if_neg ht] at hk
      simp only [activeStarCount,List.filter_cons,decide_eq_true ht,if_true,List.length_cons,
        List.map_cons,List.sum_cons,endpoints] at *
      omega

omit [IsStrictOrderedRing F] in
theorem activeStarCount_le_queries (ts : List (StarSpec n F)) :
    activeStarCount ts ≤ (ts.map StarSpec.queryCount).sum := by
  classical
  induction ts with
  | nil => simp [activeStarCount]
  | cons t ts ih =>
    by_cases ht : t.knots = []
    · simp [activeStarCount,ht,StarSpec.queryCount] at ih ⊢
      exact ih
    · have hc := star_depth_le_count t
      have hp := List.length_pos_iff.mpr ht
      simp [activeStarCount,ht] at ih ⊢
      omega

private def Meets (S E : Finset (Fin n)) : Prop :=
  ∃ i ∈ S, i ∈ E

private noncomputable def hitCount (L : List (Finset (Fin n))) (E : Finset (Fin n)) : ℕ := by
  classical
  exact (L.filter fun S => decide (Meets S E)).length

private theorem hitCount_card (L : List (Finset (Fin n))) (E : Finset (Fin n))
    (hdis : L.Pairwise Disjoint) : hitCount L E ≤ E.card := by
  classical
  induction L generalizing E with
  | nil => simp [hitCount]
  | cons S L ih =>
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp hdis
    by_cases h : Meets S E
    · obtain ⟨i,hi,hiE⟩ := h
      have hcon : hitCount L E = hitCount L (E.erase i) := by
        unfold hitCount
        apply congrArg List.length
        apply List.filter_congr
        intro T hT
        have heq : Meets T E ↔ Meets T (E.erase i) := by
          constructor
          · rintro ⟨j,hjT,hjE⟩
            have hne : j ≠ i := fun he => (Finset.disjoint_left.mp (hd T hT) hi) (he ▸ hjT)
            exact ⟨j,hjT,Finset.mem_erase.mpr ⟨hne,hjE⟩⟩
          · rintro ⟨j,hjT,hjE⟩
            exact ⟨j,hjT,(Finset.mem_erase.mp hjE).2⟩
        by_cases hx : Meets T E
        · simp [hx,heq.mp hx]
        · have hx' : ¬Meets T (E.erase i) := fun h => hx (heq.mpr h)
          simp [hx,hx']
      have hh := ih (E.erase i) ht
      rw [← hcon,Finset.card_erase_of_mem hiE] at hh
      have hp := Finset.card_pos.mpr ⟨i,hiE⟩
      have hp' : Meets S E := ⟨i,hi,hiE⟩
      have he : hitCount (S::L) E = hitCount L E+1 := by simp [hitCount,hp']
      omega
    · have he : hitCount (S::L) E = hitCount L E := by simp [hitCount,h]
      exact he ▸ ih E ht

private theorem filter_length_mono {A : Type*} (p q : A → Bool) (L : List A)
    (h : ∀ a ∈ L, p a = true → q a = true) : (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have htail := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    have hhead := h a (by simp)
    cases hp : p a <;> cases hq : q a <;> simp_all
    omega

omit [IsStrictOrderedRing F] in
theorem protection_count_le_slots (D : Dataset n F) (st : StarSpec n F)
    (pre post : List (StarSpec n F)) (hs : D.stars = pre ++ st :: post) :
    targetExternalBit D st + externallyProtectedCount D st ≤
      D.queryCount-st.queryCount + activeStarCount (pre ++ post) := by
  classical
  let E := endpoints (pre ++ post)
  have hE : ∀ i, ExternallyUsed D st i → i ∈ E := by
    rintro i ⟨t,ht,hne,hu⟩
    exact mem_endpoints.mpr ⟨t,other_star_mem_rest (hs ▸ ht) hne,hu⟩
  let L := st.knots.map KnotClass.sources
  have hdis : ({st.target}::L).Pairwise Disjoint := by
    apply List.pairwise_cons.mpr
    constructor
    · intro A hA
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hA
      exact Finset.disjoint_left.mpr (fun i hi hi' => st.nonself k hk i hi' (Finset.mem_singleton.mp hi))
    · simpa only [L,List.pairwise_map] using st.source_disjoint
  have hknots : externallyProtectedCount D st ≤ hitCount L E := by
    unfold externallyProtectedCount protectedCountOn hitCount L
    rw [List.filter_map,List.length_map]
    exact filter_length_mono _ _ _ (fun k _ hk => by
      obtain ⟨i,hi,hu⟩ := of_decide_eq_true hk
      exact decide_eq_true ⟨i,hi,hE i hu⟩)
  have hcap : targetExternalBit D st + externallyProtectedCount D st ≤
      hitCount ({st.target}::L) E := by
    by_cases ht : ExternallyUsed D st st.target
    · have hm : Meets ({st.target} : Finset (Fin n)) E := ⟨_,by simp,hE _ ht⟩
      simp [targetExternalBit,ht,hitCount,hm] at hknots ⊢
      omega
    · simp only [targetExternalBit,if_neg ht,zero_add]
      apply hknots.trans
      unfold hitCount
      simp only [List.filter_cons]
      split <;> simp
  have hsQ := queryCount_split D st pre post hs
  have hc := endpoint_card (pre ++ post)
  have hh := hcap.trans ((hitCount_card _ E hdis).trans hc)
  omega

omit [IsStrictOrderedRing F] in
theorem protection_count_le_twice (D : Dataset n F) (st : StarSpec n F) (hst : st ∈ D.stars) :
    targetExternalBit D st + externallyProtectedCount D st ≤ 2*(D.queryCount-st.queryCount) := by
  obtain ⟨pre,post,hs⟩ := List.mem_iff_append.mp hst
  have h := protection_count_le_slots D st pre post hs
  have hsQ := queryCount_split D st pre post hs
  have hc := activeStarCount_le_queries (pre ++ post)
  omega

end Kodd.OrderedReport
