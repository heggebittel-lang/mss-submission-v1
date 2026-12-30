import MSSColumns
namespace MSS.Tables.Six
open Kodd MSS.Singleton
noncomputable section
set_option maxHeartbeats 2200000

def short : Columns 4 := fun j => match j.val with
  | 0 => [⟨(1,0),by decide⟩,⟨(2,0),by decide⟩,⟨(3,0),by decide⟩]
  | 1 => [⟨(3,1),by decide⟩]
  | 2 => [⟨(1,2),by decide⟩]
  | _ => [⟨(1,3),by decide⟩]

def whole : Columns 4 := fun j => match j.val with
  | 0 => [⟨(1,0),by decide⟩,⟨(2,0),by decide⟩,⟨(3,0),by decide⟩]
  | 1 => [⟨(0,1),by decide⟩,⟨(2,1),by decide⟩,⟨(3,1),by decide⟩]
  | 2 => [⟨(0,2),by decide⟩,⟨(1,2),by decide⟩,⟨(3,2),by decide⟩]
  | _ => [⟨(0,3),by decide⟩,⟨(1,3),by decide⟩,⟨(2,3),by decide⟩]

def original : Row 4 ℝ := fun i => match i.val with
  | 0 => 1
  | 1 => 6
  | 2 => 7
  | _ => 21

def rate : Row 4 ℝ := fun i => match i.val with
  | 0 => 0
  | 1 => 21/2
  | 2 => 8
  | _ => 24

def revised : Row 4 ℝ := fun i => match i.val with
  | 0 => 1
  | 1 => 6
  | 2 => 25/4
  | _ => 101/16

def price (e : CompensationArc 4) : ℝ :=
  if (arcTarget e).val = 0 then (arcSource e).val else original (arcSource e) / rate (arcTarget e)

theorem shortOrdered : Ordered short price := by
  constructor
  · intro j
    fin_cases j <;> norm_num [short,arcTarget] <;> decide
  intro j
  fin_cases j <;> norm_num [short,price,original,rate,arcTarget,arcSource,increasingFrom]

theorem shortFit :
    fixedAt (singletonData (support short) price shortOrdered.positive) .plus 2 original := by
  rw [shortOrdered.columns]
  constructor
  · intro i
    fin_cases i <;> norm_num [original]
  intro j
  have hn (i : Fin 4) (hi : 2 ≤ i.val) : i ≠ 0 := by omega
  fin_cases j <;> norm_num [hn 2 (by decide),hn 3 (by decide),
    show Ori.plus ≠ Ori.minus by decide,show Ori.minus ≠ Ori.plus by decide,
    ColumnTest,short,grid,price,original,rate,
    arcTarget,arcSource,increasingFrom,pointSlopes,differences,reversal_cons_tail_iff,
    compatibleEntry,nonzeroSigns,List.filterMap_cons,List.filterMap_nil,forcedSign,switchCount.go,reversal_nil]

theorem wholeOrdered : Ordered whole price := by
  constructor
  · intro j
    fin_cases j <;> norm_num [whole,arcTarget] <;> decide
  intro j
  fin_cases j <;> norm_num [whole,price,original,rate,arcTarget,arcSource,increasingFrom]

theorem wholeFit :
    fixedAt (singletonData (support whole) price wholeOrdered.positive) .plus 1 revised := by
  rw [wholeOrdered.columns]
  constructor
  · intro i
    fin_cases i <;> norm_num [revised]
  intro j
  have hn (i : Fin 4) (hi : 2 ≤ i.val) : i ≠ 0 := by omega
  fin_cases j <;> norm_num [hn 2 (by decide),hn 3 (by decide),
    show Ori.plus ≠ Ori.minus by decide,show Ori.minus ≠ Ori.plus by decide,
    ColumnTest,whole,grid,price,original,rate,revised,
    arcTarget,arcSource,increasingFrom,pointSlopes,differences,reversal_cons_tail_iff,
    compatibleEntry,nonzeroSigns,List.filterMap_cons,List.filterMap_nil,forcedSign,switchCount.go,reversal_nil]

theorem fullSupport : support whole = Finset.univ := by
  ext ⟨⟨i,j⟩,h⟩
  simp only [mem_support,Finset.mem_univ,iff_true]
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide +revert

theorem size : (support short).card = 6 := by decide

theorem readings :
    ((whole 0).map price = [1,2,3]) ∧
    ((whole 1).map price = [2/21,2/3,2]) ∧
    ((whole 2).map price = [1/8,3/4,21/8]) ∧
    ((whole 3).map price = [1/24,1/4,7/24]) := by
  norm_num [short,whole,price,original,rate,arcSource,arcTarget,
    show (2:Fin 4) ≠ 0 by decide,
    show (3:Fin 4) ≠ 0 by decide]

theorem preserves : (support whole).card = 12 ∧
    observations (singletonData (support short) price shortOrdered.positive) ⊆
      observations (singletonData (support whole) price wholeOrdered.positive) := by
  refine ⟨by decide,?_⟩
  intro o u
  obtain ⟨e,_,rfl⟩ := (singletonObservation_iff _ _ _ o).mp u
  exact (singletonObservation_iff _ _ _ _).mpr ⟨e,by rw [fullSupport]; exact Finset.mem_univ _,rfl⟩

theorem lower (τ : Ori) (k : ℕ) (x : Row 4 ℝ)
    (p : fixedAt (singletonData (support short) price shortOrdered.positive) τ k x) :
    τ = .plus ∧ 2 ≤ k := by
  obtain ⟨_,r⟩ := (shortOrdered.columns _ _ _).mp p
  have f := r 0
  have u := (r 1).2
  have v := (r 2).2
  have w := (r 3).2
  norm_num [ColumnTest,short,price,rate,original,grid,arcSource,arcTarget,increasingFrom,
    pointSlopes,differences,reversal_cons_tail_iff,show (2:Fin 4) ≠ 0 by decide,
    show (3:Fin 4) ≠ 0 by decide,nonzeroSigns,switchCount.go] at u v w
  norm_num [ColumnTest,short,price,rate,original,grid,arcSource,arcTarget,increasingFrom,
    pointSlopes,differences,reversal_cons_tail_iff] at f
  obtain ⟨⟨a,b,c⟩,_,z⟩ := f
  cases τ with
  | minus =>
    simp only [compatibleEntry] at u w
    linarith
  | plus =>
    simp only [compatibleEntry] at u v w
    refine ⟨rfl,?_⟩
    suffices maximal : ∀ l : List ℝ, switchCount.go .plus (nonzeroSigns l) ≤ k →
        strictAlternatingFrom .plus l → l.length ≤ k by
      apply maximal _ z
      simp only [strictAlternatingFrom,Ori.flip,forcedSign_minus_iff,forcedSign_plus_iff]
      exact ⟨by linarith,by linarith,trivial⟩
    intro l m q
    rwa [(maximal_go_iff_strictAlternating _ _).mpr q] at m

/-- Both a prescribed positive start and a freely chosen common
start give the same sharp costs for these two exact reports. -/
theorem minima (P : Ori → Prop) (ok : P .plus) :
    IsLeast (localOrders (support short) price shortOrdered.positive P) 2 ∧
    IsLeast (localOrders (support whole) price wholeOrdered.positive P) 1 ∧
    IsLeast (fullOrders (support short) price P) 1 := by
  have least : IsLeast (localOrders (support short) price shortOrdered.positive P) 2 := by
    refine ⟨⟨.plus,ok,original,shortFit⟩,?_⟩
    rintro k ⟨τ,_,x,p⟩
    exact (lower τ k x p).2
  exact ⟨least,exactCompletion shortOrdered wholeOrdered fullSupport P ok (by decide) least wholeFit⟩

end
end MSS.Tables.Six
#check MSS.Tables.Six.readings
#print axioms MSS.Tables.Six.readings
#check MSS.Tables.Six.preserves
#print axioms MSS.Tables.Six.preserves
#check MSS.Tables.Six.size
#print axioms MSS.Tables.Six.size
#check MSS.Tables.Six.fullSupport
#print axioms MSS.Tables.Six.fullSupport
#check MSS.Tables.Six.shortFit
#print axioms MSS.Tables.Six.shortFit
#check MSS.Tables.Six.lower
#print axioms MSS.Tables.Six.lower
#check MSS.Tables.Six.wholeFit
#print axioms MSS.Tables.Six.wholeFit
#check MSS.Tables.Six.minima
#print axioms MSS.Tables.Six.minima
