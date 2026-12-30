import MSSPhysical

/-! Number the payment good first, then the focal sources in threshold
order, and finally all remaining goods. Only the last ordering is arbitrary. -/
namespace MSS.Link.Numbering
open Kodd Kodd.OrderedReport
variable {n K : ℕ} {F : Type*} [Field F] [LinearOrder F]
  {D : Dataset n F} {τ : Ori}

theorem extend (l : List (Fin n)) (h : l.Nodup) :
    ∃ f : Fin n → ℕ, Function.Injective f ∧ (∀ i, f i < n) ∧ l.map f = List.range l.length := by
  classical
  let b := Finset.univ.filter (fun i : Fin n => i ∉ l)
  let m := l ++ b.toList
  have v : m.Nodup := List.nodup_append.mpr ⟨h,b.nodup_toList,by
    rintro a ha c hc rfl
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hc)).2 ha⟩
  have g (i : Fin n) : i ∈ m := by simp [m,b]; exact em _
  have t : m.length ≤ n := by simpa using v.length_le_card
  refine ⟨fun i => m.idxOf i, fun i _ p => (List.idxOf_inj (g i)).mp p,
    fun i => (List.idxOf_lt_length_iff.mpr (g i)).trans_le t,?_⟩
  apply List.ext_getElem (by simp)
  intro i hi hj
  have k : i < l.length := by simpa using hi
  have r : i < m.length := by simp [m]; omega
  rw [List.getElem_range,List.getElem_map]
  simpa only [m,List.getElem_append_left k] using v.idxOf_getElem i r

theorem alternating (a : ℕ) : ∀ k : ℕ,
    everyOther (List.range' a k) = List.range' a ((k+1)/2) 2
  | 0 => rfl
  | 1 => rfl
  | k+2 => by
    rw [List.range'_succ,List.range'_succ,everyOther,alternating (a+2) k,
      show (k+2+1)/2 = (k+1)/2+1 by omega,List.range'_succ]

theorem labels (N : CriticalNormalForm D τ K) :
    ∃ f : Fin n → ℕ, Function.Injective f ∧ (∀ i, f i < n) ∧
      f N.focal.target = 0 ∧ f N.first.rep = 1 ∧
      (N.focal.knots.map KnotClass.rep).map f = List.range' 1 (K+2) ∧
      ((everyOther N.tail).map KnotClass.rep).map f = List.range' 3 ((K+1)/2) 2 ∧
      ((everyOther (N.second::N.tail)).map KnotClass.rep).map f =
        List.range' 2 ((K+2)/2) 2 := by
  have h : (N.focal.target :: N.focal.knots.map KnotClass.rep).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,reps_nodup _⟩
    intro a
    obtain ⟨q,t,e⟩ := List.mem_map.mp a
    exact N.focal.nonself q t _ q.rep_mem e
  obtain ⟨f,g,r,w⟩ := extend _ h
  rw [List.length_cons,List.length_map,N.depth_eq,List.range_eq_range',List.range'_succ,
    List.map_cons,List.cons.injEq] at w
  refine ⟨f,g,r,w.1,?_,w.2,?_,?_⟩
  all_goals
    have e := w.2
    rw [N.knots_eq,List.map_cons,List.map_cons,List.range'_succ,List.cons.injEq] at e
  · exact e.1
  · obtain ⟨_,a⟩ := e
    rw [List.map_cons,List.map_cons,List.range'_succ,List.cons.injEq] at a
    rw [everyOther_map,everyOther_map,a.2,alternating]
  rw [everyOther_map,everyOther_map,e.2,alternating]

end MSS.Link.Numbering
#check MSS.Link.Numbering.labels
#print axioms MSS.Link.Numbering.labels
