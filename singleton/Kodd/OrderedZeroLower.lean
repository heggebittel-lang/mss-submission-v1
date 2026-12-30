import Kodd.OrderedLower

set_option autoImplicit false

namespace Kodd.OrderedReport

variable {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem unique_count_one {A : Type*} (w : A → ℕ) (L : List A)
    (h : (L.map w).sum = 1) :
    ∃ a ∈ L, w a = 1 ∧ ∀ b ∈ L, w b ≠ 0 → b = a := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons] at h
    by_cases hx : w x = 0
    · obtain ⟨a,ha,hw,hu⟩ := ih (by omega)
      refine ⟨a,List.mem_cons_of_mem x ha,hw,fun b hb hp => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (hp hx).elim
      · exact hu b hb hp
    · refine ⟨x,by simp,by omega,fun b hb hp => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · have hle := list_count_mem_le_sum _ (List.mem_map.mpr ⟨b,hb,rfl⟩ : w b ∈ xs.map w)
        omega

omit [IsStrictOrderedRing F] in
private theorem one_query_star (st : StarSpec n F) (h : st.queryCount = 1) :
    ∃ k : KnotClass n F, st.knots = [k] ∧ k.sources.card = 1 := by
  have hd := star_depth_le_count st
  have hn : st.knots ≠ [] := by
    intro he
    simp [StarSpec.queryCount,he] at h
  have hl := List.length_pos_iff.mpr hn
  obtain ⟨k,hk⟩ := List.length_eq_one_iff.mp (show st.knots.length = 1 by omega)
  exact ⟨k,hk,by simpa [StarSpec.queryCount,hk] using h⟩

omit [IsStrictOrderedRing F] in
private theorem singleton_tie (α : Row n F) {k : KnotClass n F} (h : k.sources.card = 1) :
    ∀ i ∈ k.sources, α i = α k.rep :=
  fun _ hi => congrArg α (Finset.card_le_one_iff.mp h.le hi k.rep_mem)

/-- Appendix A.1, after locating the two-knot focal star. Its curvature
    is made exactly zero, and the single outside query selects the direction. -/
theorem two_knots_one_outside_zero (D : Dataset n F) (st : StarSpec n F) (α : Row n F)
    (f s : KnotClass n F) (hst : st ∈ D.stars) (ha : ∀ i, 0 < α i) (hk : st.knots = [f,s])
    (hQ : st.queryCount = 2) (hq : D.queryCount-st.queryCount = 1) :
    D.CommonFits 0 := by
  obtain ⟨pre,post,hs⟩ := List.mem_iff_append.mp hst
  have htotal := queryCount_split D st pre post hs
  obtain ⟨u,hu,huQ,huniq⟩ := unique_count_one StarSpec.queryCount (pre++post) (by omega)
  obtain ⟨k,huk,hkc⟩ := one_query_star u huQ
  have hother : ∀ t ∈ D.stars, t ≠ st → t.knots = [] ∨ t = u := by
    intro t ht hne
    by_cases he : t.knots = []
    · exact Or.inl he
    · exact Or.inr (huniq t (other_star_mem_rest (hs ▸ ht) hne) (by
        have hf := List.length_pos_iff.mpr he
        have hd := star_depth_le_count t
        omega))
  have hD := (List.pairwise_cons.mp (hk ▸ st.source_disjoint)).1 s (by simp)
  have hfs : f.rep ≠ s.rep := fun he =>
    Finset.disjoint_left.mp hD f.rep_mem (he.symm ▸ s.rep_mem)
  have hfJ : f.rep ≠ st.target := st.nonself f (by simp [hk]) f.rep f.rep_mem
  have hsJ : s.rep ≠ st.target := st.nonself s (by simp [hk]) s.rep s.rep_mem
  have hbs : f.threshold < s.threshold := (List.pairwise_cons.mp (hk ▸ st.threshold_strict)).1 s (by simp)
  have hfcard := Finset.card_pos.mpr ⟨f.rep,f.rep_mem⟩
  have hscard := Finset.card_pos.mpr ⟨s.rep,s.rep_mem⟩
  simp only [StarSpec.queryCount,hk,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hQ
  let β := Function.update (Function.update α f.rep (f.threshold*α st.target)) s.rep (s.threshold*α st.target)
  have hβf : β f.rep = f.threshold*α st.target := by simp [β,hfs]
  have hβs : β s.rep = s.threshold*α st.target := by simp [β]
  have hβJ : β st.target = α st.target := by simp [β,Ne.symm hfJ,Ne.symm hsJ]
  have hpos : ∀ i, 0 < β i := by
    intro i
    by_cases hi : i = s.rep
    · subst i; rw [hβs]; exact mul_pos s.threshold_pos (ha _)
    · by_cases hj : i = f.rep
      · subst i; rw [hβf]; exact mul_pos f.threshold_pos (ha _)
      · simpa only [β,Function.update_of_ne hi,Function.update_of_ne hj] using ha i
  have hft : TieConsistent β st := by
    intro c hc
    rw [hk] at hc
    have hc' : c = f ∨ c = s := by simpa using hc
    rcases hc' with rfl | rfl
    · exact singleton_tie β (by omega)
    · exact singleton_tie β (by omega)
  have hfo : StrictGainOrder β st := by
    simpa [StrictGainOrder,hk,hβf,hβs] using mul_lt_mul_of_pos_right hbs (ha st.target)
  have hfirst : β f.rep/f.threshold = α st.target := by
    rw [hβf]
    field_simp [f.threshold_pos.ne']
  have hsecond : (β s.rep-β f.rep)/(s.threshold-f.threshold) = α st.target := by
    rw [hβs,hβf]
    field_simp [(sub_pos.mpr hbs).ne']
  have hfcurv : curvatureDiffs β st = [0,0] := by
    simp only [curvatureDiffs,positiveSecants,hk,secantTail,differences,hfirst,hsecond,hβJ,sub_self]
  let d := β k.rep/k.threshold-β u.target
  let η := chooseSign d
  have hucurv : curvatureDiffs β u = [d] := by
    simp only [curvatureDiffs,positiveSecants,huk,secantTail,differences,d]
  have hurev : reversalAtMost η 0 (curvatureDiffs β u) := by
    rw [hucurv]
    exact (saturated_cons η 0 d [] (by simp)).mpr (chooseSign_compatible d)
  have hfrev : reversalAtMost η 0 (curvatureDiffs β st) := by
    rw [hfcurv]
    refine ⟨[η,η],?_,rfl,by simp [switchCount,switchCount.go]⟩
    cases η <;> simp [compatibleCompletion,compatibleEntry]
  have hbase : BaseFeasible D β := by
    refine ⟨hpos,?_,?_⟩
    · intro t ht
      by_cases he : t = st
      · simpa only [he] using hft
      · rcases hother t ht he with hnil | rfl
        · simp [TieConsistent,hnil]
        · intro c hc
          have hck : c = k := by simpa only [huk,List.mem_singleton] using hc
          subst c
          exact singleton_tie β hkc
    · intro t ht
      by_cases he : t = st
      · simpa only [he] using hfo
      · rcases hother t ht he with hnil | rfl
        · simp [StrictGainOrder,hnil]
        · simp [StrictGainOrder,huk]
  have hfixed : D.FixedFits η 0 := (fixedFits_iff_exists D η 0).mpr ⟨β,hbase,fun t ht => by
    by_cases he : t = st
    · simpa only [he] using hfrev
    · rcases hother t ht he with hnil | rfl
      · simpa only [curvatureDiffs,positiveSecants,hnil,differences] using reversal_nil η 0
      · exact hurev⟩
  rw [commonFits_iff]
  cases hη : η with
  | plus => exact Or.inl (hη ▸ hfixed)
  | minus => exact Or.inr (hη ▸ hfixed)

/-- The three-question pointwise lower bound for the common sign at K=0,
    over any ordered field. -/
theorem common_zero_lower (D : Dataset n F) (hQ : D.queryCount ≤ 3)
    (hh : D.CommonFits 1) : D.CommonFits 0 := by
  by_contra hn
  rw [commonFits_iff] at hh
  obtain ⟨τ,hτ,hlo⟩ : ∃ τ : Ori, D.FixedFits τ 1 ∧ ¬D.FixedFits τ 0 := by
    rcases hh with hp | hm
    · exact ⟨.plus,hp,fun h => hn ((commonFits_iff D 0).mpr (Or.inl h))⟩
    · exact ⟨.minus,hm,fun h => hn ((commonFits_iff D 0).mpr (Or.inr h))⟩
  obtain ⟨_,st,hst,hd,hstQ,hq,_,_⟩ := critical_counts D τ 0 hτ hlo hQ
  obtain ⟨f,s,hk⟩ := List.length_eq_two.mp hd
  obtain ⟨α,hp,_⟩ := (fixedFits_iff_exists D τ 1).mp hτ
  exact hn (two_knots_one_outside_zero D st α f s hst hp.1 hk hstQ hq)

end Kodd.OrderedReport
