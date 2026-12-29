import MSSRoute
namespace MSS.Five
open Kodd
variable {n : ℕ}
private theorem freeGrids {E : Finset (CompensationArc n)} {a : CompensationArc n → ℝ}
    (ha : ∀ e ∈ E, 0 < a e) (α : Row n ℝ) (hα : ∀ i, 0 < α i) (K : ℕ)
    (arcs : Fin n → List (CompensationArc n))
    (hc : ∀ j e, e ∈ arcs j ↔ e ∈ E ∧ arcTarget e = j)
    (ho : ∀ j, increasingFrom 0 ((arcs j).map a))
    (hf : ∀ j, increasingFrom 0 ((arcs j).map (fun e => α (arcSource e))) ∧
      ∃ τ, reversalAtMost τ K (differences (α j) (pointSlopes 0 0
        ((arcs j).map (fun e => (a e,α (arcSource e))))))) :
    freeAt (singletonData E a ha) K α := by
  have hi (e : CompensationArc n) (he : e ∈ E) (f : CompensationArc n) (hf : f ∈ E)
      (hj : arcTarget e = arcTarget f) (ht : a e = a f) : e = f := by
    have hnd := (((increasingFrom_iff 0 _).mp (ho (arcTarget e))).2).nodup
    exact List.inj_on_of_nodup_map hnd ((hc _ _).mpr ⟨he,rfl⟩)
      ((hc _ _).mpr ⟨hf,hj.symm⟩) ht
  have hg (st : Star n ℝ) (hs : st ∈ (singletonData E a ha).stars) :=
    star_grid_base_and_curvature st α (singleton_star_grid st hs (arcs st.target) (hc _) (ho _) α)
  refine ⟨⟨hα,?_⟩,?_⟩
  · intro st hs
    refine ⟨singleton_star_no_ties st hs hi α,?_⟩
    rw [(hg st hs).1]
    simpa only [List.map_map,Function.comp_def] using (hf st.target).1
  · intro st hs
    rw [(hg st hs).2]
    exact (hf st.target).2


def budgets (n : ℕ) : Set ℕ :=
  {q | ∃ (E : Finset (CompensationArc n)) (a : CompensationArc n → ℝ)
      (p : ∀ e ∈ E, 0 < a e), E.card = q ∧ (∃ g, freeAt (singletonData E a p) 1 g) ∧
      ¬ ∃ g, freeAt (singletonData E a p) 0 g}

theorem rawSix (A B C : Fin n) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) :
    IsLeast (budgets n) 6 := by
  classical
  let ba : CompensationArc n := ⟨(B,A),ab.symm⟩
  let ca : CompensationArc n := ⟨(C,A),ac.symm⟩
  let ax : CompensationArc n := ⟨(A,B),ab⟩
  let cb : CompensationArc n := ⟨(C,B),bc.symm⟩
  let bx : CompensationArc n := ⟨(B,C),bc⟩
  let ay : CompensationArc n := ⟨(A,C),ac⟩
  let E : Finset (CompensationArc n) := {ba,ca,ax,cb,bx,ay}
  let a (e : CompensationArc n) := if arcSource e = C ∨ e = ay then (2:ℝ) else 1
  have p : ∀ e ∈ E, 0 < a e := by intro e _; unfold a; split <;> norm_num
  let arcs (j : Fin n) := if j = A then [ba,ca] else if j = B then [ax,cb]
    else if j = C then [bx,ay] else []
  have cover (j e) : e ∈ arcs j ↔ e ∈ E ∧ arcTarget e = j := by
    simp only [arcs,E,Finset.mem_insert,Finset.mem_singleton]
    have v : arcTarget ba = A := rfl
    have w : arcTarget ca = A := rfl
    have x : arcTarget ax = B := rfl
    have y : arcTarget cb = B := rfl
    have z : arcTarget bx = C := rfl
    have u : arcTarget ay = C := rfl
    split_ifs <;> simp only [List.mem_cons,List.not_mem_nil] <;> grind
  have ord (j) : increasingFrom 0 ((arcs j).map a) := by
    unfold arcs
    split_ifs <;> norm_num [increasingFrom,a,arcSource,ba,ca,ax,cb,bx,ay,
      Subtype.mk.injEq,ab,ac,bc,ab.symm,ac.symm,bc.symm]
  refine ⟨⟨E,a,p,?_,?_,?_⟩,?_⟩
  · simp [E,ba,ca,ax,cb,bx,ay,Subtype.mk.injEq,ab,ac,bc,ab.symm,ac.symm,bc.symm]
  · let g (i : Fin n) := if i = A then (2:ℝ) else if i = B then 1 else 3
    refine ⟨g,freeGrids p g (by intro i; unfold g; split_ifs <;> norm_num) 1 arcs cover ord ?_⟩
    intro j
    constructor
    · unfold arcs
      split_ifs <;> norm_num [g,arcSource,ba,ca,ax,cb,bx,ay,increasingFrom,ab.symm,ac.symm,bc.symm]
    · have l : (arcs j).length ≤ 2 := by unfold arcs; split_ifs <;> simp
      generalize eq : arcs j = xs at *
      cases xs with
      | nil => exact ⟨.plus,reversal_nil _ _⟩
      | cons e es =>
        cases es with
        | nil => exact ⟨_,(saturated_cons _ _ _ _ (by simp [pointSlopes])).mpr (chooseSign_compatible _)⟩
        | cons f fs =>
          have : fs = [] := by simpa using l
          subst fs
          exact ⟨_,(saturated_cons _ _ _ _ (by simp [pointSlopes])).mpr (chooseSign_compatible _)⟩
  · rintro ⟨g,b,h⟩
    have low : g B < g A := singleton_gain_lt b (e := bx) (f := ay)
      (by simp [E]) (by simp [E]) rfl (by norm_num [a,bx,ay,arcSource,ab.symm,bc])
    have atRow (e) (he : e ∈ E) :
        ∃ τ, reversalAtMost τ 0 (differences (g (arcTarget e)) (pointSlopes 0 0
          ((arcs (arcTarget e)).map (fun f => (a f,g (arcSource f)))))) := by
      obtain ⟨st,hs,_,_,eq,_⟩ := singletonData_observes E a p e he
      have r := h st hs
      rw [(star_grid_base_and_curvature st g (singleton_star_grid st hs
        (arcs st.target) (cover _) (ord _) g)).2,eq] at r
      exact r
    have u := atRow ba (by simp [E])
    have v := atRow ax (by simp [E])
    norm_num [arcs,arcTarget,arcSource,ba,ca,ax,cb,ay,a,ab,ac,bc,ab.symm,ac.symm,bc.symm,
      pointSlopes,differences] at u v
    rcases Cycles.constant u with m|m <;> rcases Cycles.constant v with q|q <;> linarith
  · rintro _ ⟨D,t,f,rfl,⟨g,h⟩,l⟩
    exact sixLower D t f h l

theorem sixExact (n : ℕ) (h : 3 ≤ n) : IsLeast (budgets n) 6 :=
  rawSix ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩ (by simp) (by simp) (by simp)
end MSS.Five
#check MSS.Five.sixExact
#print axioms MSS.Five.sixExact
