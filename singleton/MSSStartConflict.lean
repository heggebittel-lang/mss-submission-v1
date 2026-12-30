import MSSColumns
namespace MSS.Tables.Conflict
open Kodd MSS.Singleton
noncomputable section
set_option maxHeartbeats 2200000

def short : Columns 3 := fun j => match j.val with
  | 0 => [⟨(1,0),by decide⟩,⟨(2,0),by decide⟩]
  | 1 => [⟨(2,1),by decide⟩]
  | _ => [⟨(1,2),by decide⟩]

def whole : Columns 3 := fun j => match j.val with
  | 0 => [⟨(1,0),by decide⟩,⟨(2,0),by decide⟩]
  | 1 => [⟨(0,1),by decide⟩,⟨(2,1),by decide⟩]
  | _ => [⟨(0,2),by decide⟩,⟨(1,2),by decide⟩]

def revised : Row 3 ℝ := fun i => match i.val with
  | 0 => 1
  | 1 => 2
  | _ => 3

def price (e : CompensationArc 3) : ℝ :=
  if (arcTarget e).val = 0 then (arcSource e).val
  else if (arcSource e).val = 0 then 1/4
  else if (arcTarget e).val = 1 then 1/2 else 2

theorem shortOrdered : Ordered short price := by
  constructor
  · intro j
    fin_cases j <;> norm_num [short,arcTarget]
    decide
  intro j
  fin_cases j <;> norm_num [short,price,arcTarget,arcSource,increasingFrom]

theorem wholeOrdered : Ordered whole price := by
  constructor
  · intro j
    fin_cases j <;> norm_num [whole,arcTarget]
    decide
  intro j
  fin_cases j <;> norm_num [whole,price,arcTarget,arcSource,increasingFrom]

theorem wholeFit :
    fixedAt (singletonData (support whole) price wholeOrdered.positive) .plus 1 revised := by
  rw [wholeOrdered.columns]
  constructor
  · intro i
    fin_cases i <;> norm_num [revised]
  intro j
  have hn (i : Fin 3) (hi : 2 ≤ i.val) : i ≠ 0 := by omega
  fin_cases j <;> norm_num [hn 2 (by decide),show (2:Fin 3) ≠ 1 by decide,
    show Ori.plus ≠ Ori.minus by decide,show Ori.minus ≠ Ori.plus by decide,
    ColumnTest,whole,grid,price,revised,
    arcTarget,arcSource,increasingFrom,pointSlopes,differences,reversal_cons_tail_iff,
    compatibleEntry,nonzeroSigns,List.filterMap_cons,List.filterMap_nil,forcedSign,switchCount.go,reversal_nil]

theorem fullSupport : support whole = Finset.univ := by
  ext ⟨⟨i,j⟩,h⟩
  simp only [mem_support,Finset.mem_univ,iff_true]
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide +revert

theorem size : (support short).card = 4 := by decide

theorem impossible (τ : Ori) (k : ℕ) :
    ¬ singletonFeasible (support short) price shortOrdered.positive τ k := by
  rintro ⟨x,p⟩
  have r := ((shortOrdered.columns _ _ _).mp p).2
  have f := (r 0).1
  have u := (r 1).2
  have v := (r 2).2
  norm_num [short,price,grid,arcSource,arcTarget,increasingFrom,pointSlopes,
    differences,reversal_cons_tail_iff,show (2:Fin 3) ≠ 0 by decide,
    show (2:Fin 3) ≠ 1 by decide,nonzeroSigns,switchCount.go] at f u v
  cases τ <;> simp only [compatibleEntry] at u v <;> linarith

theorem essential (P : Ori → Prop) (ok : P .plus) :
    localOrders (support short) price shortOrdered.positive P = ∅ ∧
    IsLeast (fullOrders (support short) price P) 1 ∧
    IsLeast (localOrders (support whole) price wholeOrdered.positive P) 1 := by
  have pos (e) : 0 < price e := wholeOrdered.positive e (by rw [fullSupport]; simp)
  have lift (E : Finset (CompensationArc 3)) (ha : ∀ e ∈ E, 0 < price e)
      (eq : E = Finset.univ) {τ : Ori} {k : ℕ} (f : singletonFeasible E price ha τ k) :
      completeFeasible price pos τ k := by
    subst E
    exact f
  have transfer {k : ℕ} (f : k ∈ localOrders (support whole) price wholeOrdered.positive P) :
      k ∈ fullOrders (support short) price P := by
    obtain ⟨s,v,u⟩ := f
    exact ⟨s,v,price,pos,fun _ _ => rfl,lift _ wholeOrdered.positive fullSupport u⟩
  have high : 1 ∈ localOrders (support whole) price wholeOrdered.positive P :=
    ⟨.plus,ok,revised,wholeFit⟩
  have low : ∀ k ∈ fullOrders (support short) price P, 1 ≤ k := by
    rintro (_|k) ⟨τ,_,q⟩
    · exact (impossible τ 0 ((projected_zero_iff_local (ha := shortOrdered.positive)).mp q)).elim
    · exact Nat.succ_pos k
  refine ⟨?_,⟨transfer high,fun _ h => low _ h⟩,⟨high,fun _ h => low _ (transfer h)⟩⟩
  apply Set.eq_empty_of_forall_notMem
  rintro k ⟨τ,_,h⟩
  exact impossible τ k h

end
end MSS.Tables.Conflict
#check MSS.Tables.Conflict.impossible
#print axioms MSS.Tables.Conflict.impossible
#check MSS.Tables.Conflict.wholeFit
#print axioms MSS.Tables.Conflict.wholeFit
#check MSS.Tables.Conflict.essential
#print axioms MSS.Tables.Conflict.essential
