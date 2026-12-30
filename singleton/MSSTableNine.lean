import MSSColumns
namespace MSS.Tables.Nine
open Kodd MSS.Singleton
noncomputable section
set_option maxHeartbeats 2200000

def short : Columns 6 := fun j => match j.val with
  | 0 => [⟨(1,0),by decide⟩,⟨(2,0),by decide⟩,⟨(3,0),by decide⟩,⟨(4,0),by decide⟩,⟨(5,0),by decide⟩]
  | 1 => [⟨(2,1),by decide⟩]
  | 2 => [⟨(3,2),by decide⟩]
  | 3 => [⟨(5,3),by decide⟩]
  | 4 => [⟨(1,4),by decide⟩]
  | _ => []

def whole : Columns 6 := fun j => match j.val with
  | 0 => [⟨(1,0),by decide⟩,⟨(2,0),by decide⟩,⟨(3,0),by decide⟩,⟨(4,0),by decide⟩,⟨(5,0),by decide⟩]
  | 1 => [⟨(0,1),by decide⟩,⟨(2,1),by decide⟩,⟨(3,1),by decide⟩,⟨(4,1),by decide⟩,⟨(5,1),by decide⟩]
  | 2 => [⟨(0,2),by decide⟩,⟨(1,2),by decide⟩,⟨(3,2),by decide⟩,⟨(4,2),by decide⟩,⟨(5,2),by decide⟩]
  | 3 => [⟨(0,3),by decide⟩,⟨(1,3),by decide⟩,⟨(2,3),by decide⟩,⟨(4,3),by decide⟩,⟨(5,3),by decide⟩]
  | 4 => [⟨(0,4),by decide⟩,⟨(1,4),by decide⟩,⟨(2,4),by decide⟩,⟨(3,4),by decide⟩,⟨(5,4),by decide⟩]
  | _ => [⟨(0,5),by decide⟩,⟨(1,5),by decide⟩,⟨(2,5),by decide⟩,⟨(3,5),by decide⟩,⟨(4,5),by decide⟩]

def original : Row 6 ℝ := fun i => match i.val with
  | 0 => 1
  | 1 => 6
  | 2 => 7
  | 3 => 21
  | 4 => 22
  | _ => 66

def rate : Row 6 ℝ := fun i => match i.val with
  | 0 => 0
  | 1 => 7
  | 2 => 7
  | 3 => 33
  | 4 => 24
  | _ => 66

def revised : Row 6 ℝ := fun i => match i.val with
  | 0 => 1
  | 1 => 6
  | 2 => 601/100
  | 3 => 60101/10000
  | 4 => 6010101/1000000
  | _ => 601010101/100000000

def price (e : CompensationArc 6) : ℝ :=
  if (arcTarget e).val = 0 then (arcSource e).val else original (arcSource e) / rate (arcTarget e)

theorem shortOrdered : Ordered short price := by
  constructor
  · intro j
    fin_cases j <;> norm_num [short,arcTarget] <;> decide
  intro j
  fin_cases j <;> norm_num [short,price,original,rate,arcTarget,arcSource,increasingFrom]

theorem shortFit :
    fixedAt (singletonData (support short) price shortOrdered.positive) .plus 4 original := by
  rw [shortOrdered.columns]
  constructor
  · intro i
    fin_cases i <;> norm_num [original]
  intro j
  have hn (i : Fin 6) (hi : 2 ≤ i.val) : i ≠ 0 := by omega
  fin_cases j <;> norm_num [hn 2 (by decide),hn 3 (by decide),hn 4 (by decide),hn 5 (by decide),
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
  have hn (i : Fin 6) (hi : 2 ≤ i.val) : i ≠ 0 := by omega
  fin_cases j <;> norm_num [hn 2 (by decide),hn 3 (by decide),hn 4 (by decide),hn 5 (by decide),
    show Ori.plus ≠ Ori.minus by decide,show Ori.minus ≠ Ori.plus by decide,
    ColumnTest,whole,grid,price,original,rate,revised,
    arcTarget,arcSource,increasingFrom,pointSlopes,differences,reversal_cons_tail_iff,
    compatibleEntry,nonzeroSigns,List.filterMap_cons,List.filterMap_nil,forcedSign,switchCount.go,reversal_nil]

theorem fullSupport : support whole = Finset.univ := by
  ext ⟨⟨i,j⟩,h⟩
  simp only [mem_support,Finset.mem_univ,iff_true]
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide +revert

theorem size : (support short).card = 9 := by decide

theorem readings :
    ((whole 0).map price = [1,2,3,4,5]) ∧
    ((short 1).map price = [1]) ∧ ((short 2).map price = [3]) ∧
    ((short 3).map price = [2]) ∧ ((short 4).map price = [1/4]) ∧
    (short 5 = []) := by
  norm_num [short,whole,price,original,rate,arcSource,arcTarget,
    show (2:Fin 6) ≠ 0 by decide,
    show (3:Fin 6) ≠ 0 by decide,
    show (4:Fin 6) ≠ 0 by decide,
    show (5:Fin 6) ≠ 0 by decide]

theorem preserves : (support whole).card = 30 ∧
    observations (singletonData (support short) price shortOrdered.positive) ⊆
      observations (singletonData (support whole) price wholeOrdered.positive) := by
  refine ⟨by decide,?_⟩
  intro o u
  obtain ⟨e,_,rfl⟩ := (singletonObservation_iff _ _ _ o).mp u
  exact (singletonObservation_iff _ _ _ _).mpr ⟨e,by rw [fullSupport]; exact Finset.mem_univ _,rfl⟩

theorem calibration : revised 0 = original 0 ∧ revised 1 = original 1 ∧
    ∀ i : Fin 5, 1 ≤ i.val →
      revised i.succ = revised i.castSucc + 1 / (10:ℝ)^(2*i.val) := by
  refine ⟨by norm_num [original,revised],by norm_num [original,revised],?_⟩
  intro i
  fin_cases i <;> norm_num [revised,Fin.succ]


theorem lower (τ : Ori) (k : ℕ) (x : Row 6 ℝ)
    (p : fixedAt (singletonData (support short) price shortOrdered.positive) τ k x) :
    τ = .plus ∧ 4 ≤ k := by
  obtain ⟨_,r⟩ := (shortOrdered.columns _ _ _).mp p
  have f := r 0
  have u := (r 1).2
  have v := (r 2).2
  have w := (r 3).2
  have y := (r 4).2
  norm_num [ColumnTest,short,price,rate,original,grid,arcSource,arcTarget,increasingFrom,
    pointSlopes,differences,reversal_cons_tail_iff,show (2:Fin 6) ≠ 0 by decide,
    show (3:Fin 6) ≠ 0 by decide,show (4:Fin 6) ≠ 0 by decide,nonzeroSigns,switchCount.go] at u v w y
  norm_num [ColumnTest,short,price,rate,original,grid,arcSource,arcTarget,increasingFrom,
    pointSlopes,differences,reversal_cons_tail_iff] at f
  obtain ⟨⟨a,b,c,d,e⟩,_,z⟩ := f
  cases τ with
  | minus =>
    simp only [compatibleEntry] at u
    linarith
  | plus =>
    simp only [compatibleEntry] at u v w y
    refine ⟨rfl,?_⟩
    suffices maximal : ∀ l : List ℝ, switchCount.go .plus (nonzeroSigns l) ≤ k →
        strictAlternatingFrom .plus l → l.length ≤ k by
      apply maximal _ z
      simp only [strictAlternatingFrom,Ori.flip,forcedSign_minus_iff,forcedSign_plus_iff]
      exact ⟨by linarith,by linarith,by linarith,by linarith,trivial⟩
    intro l m q
    rwa [(maximal_go_iff_strictAlternating _ _).mpr q] at m

/-- Both a prescribed positive start and a freely chosen common
start give the same sharp costs for these two exact reports. -/
theorem minima (P : Ori → Prop) (ok : P .plus) :
    IsLeast (localOrders (support short) price shortOrdered.positive P) 4 ∧
    IsLeast (localOrders (support whole) price wholeOrdered.positive P) 1 ∧
    IsLeast (fullOrders (support short) price P) 1 := by
  have least : IsLeast (localOrders (support short) price shortOrdered.positive P) 4 := by
    refine ⟨⟨.plus,ok,original,shortFit⟩,?_⟩
    rintro k ⟨τ,_,x,p⟩
    exact (lower τ k x p).2
  exact ⟨least,exactCompletion shortOrdered wholeOrdered fullSupport P ok (by decide) least wholeFit⟩

end
end MSS.Tables.Nine
#check MSS.Tables.Nine.calibration
#print axioms MSS.Tables.Nine.calibration
#check MSS.Tables.Nine.readings
#print axioms MSS.Tables.Nine.readings
#check MSS.Tables.Nine.preserves
#print axioms MSS.Tables.Nine.preserves
#check MSS.Tables.Nine.size
#print axioms MSS.Tables.Nine.size
#check MSS.Tables.Nine.fullSupport
#print axioms MSS.Tables.Nine.fullSupport
#check MSS.Tables.Nine.shortFit
#print axioms MSS.Tables.Nine.shortFit
#check MSS.Tables.Nine.lower
#print axioms MSS.Tables.Nine.lower
#check MSS.Tables.Nine.wholeFit
#print axioms MSS.Tables.Nine.wholeFit
#check MSS.Tables.Nine.minima
#print axioms MSS.Tables.Nine.minima
