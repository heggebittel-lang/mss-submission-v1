import MSSSmall
namespace MSS.PL
open Three Set
variable {ι : Type} [DecidableEq ι] [Fintype ι]

structure Four (ι : Type) where
  A : ι
  B : ι
  C : ι
  J : ι
  t : Trio A B C
  ja : J ≠ A
  jb : J ≠ B
  jc : J ≠ C

structure Times4 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 0 < a
  ab : a < b
  bc : b < c
  cd : c < d

variable (F : Four ι) (r : Times4)

def Four.menu : Finset (Finset ι) := {{F.A},{F.A,F.B},{F.A,F.C},{F.B,F.C}}

noncomputable def Four.answer (S : Finset ι) :=
  if S = {F.A} then r.a else if S = {F.A,F.B} then r.b else if S = {F.A,F.C} then r.c else r.d

omit [Fintype ι] in
theorem Four.diff :
    ({F.A} : Finset ι) ≠ {F.A,F.B} ∧ ({F.A} : Finset ι) ≠ {F.A,F.C} ∧
    ({F.A} : Finset ι) ≠ {F.B,F.C} ∧ ({F.A,F.B} : Finset ι) ≠ {F.A,F.C} ∧
    ({F.A,F.B} : Finset ι) ≠ {F.B,F.C} ∧ ({F.A,F.C} : Finset ι) ≠ {F.B,F.C} := by
  have a := F.t.ab
  have b := F.t.ac
  have c := F.t.bc
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro h
    have i := Finset.ext_iff.mp h F.A
    have j := Finset.ext_iff.mp h F.B
    have k := Finset.ext_iff.mp h F.C
    simp [a,b,c,a.symm,b.symm] at *

omit [Fintype ι] in
theorem Four.answers :
    F.answer r {F.A} = r.a ∧ F.answer r {F.A,F.B} = r.b ∧
    F.answer r {F.A,F.C} = r.c ∧ F.answer r {F.B,F.C} = r.d := by
  obtain ⟨a,b,c,d,e,f⟩ := F.diff
  simp [Four.answer,a.symm,b.symm,c.symm,d.symm,e.symm,f.symm]

noncomputable def Four.data : Report ι where
  asks j S t := j = F.J ∧ S ∈ F.menu ∧ t = F.answer r S
  legal := by
    rintro j S t ⟨rfl,h,rfl⟩
    obtain ⟨a,b,c,d⟩ := F.answers r
    simp only [Four.menu,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals simp [F.ja,F.jb,F.jc,a,b,c,d,r.ha,r.ha.trans r.ab,
      (r.ha.trans r.ab).trans r.bc,((r.ha.trans r.ab).trans r.bc).trans r.cd]
  unique := by rintro j S t u ⟨_,_,rfl⟩ ⟨_,_,rfl⟩; rfl
  nodes j := if j = F.J then [r.a,r.b,r.c,r.d] else []
  cover := by
    intro j t
    obtain ⟨a,b,c,d⟩ := F.answers r
    by_cases hj : j = F.J
    · simp only [hj,if_true,List.mem_cons,List.not_mem_nil,or_false,true_and]
      constructor
      · rintro (rfl|rfl|rfl|rfl)
        · exact ⟨_,by simp [Four.menu],a.symm⟩
        · exact ⟨_,by simp [Four.menu],b.symm⟩
        · exact ⟨_,by simp [Four.menu],c.symm⟩
        · exact ⟨_,by simp [Four.menu],d.symm⟩
      · rintro ⟨S,h,rfl⟩
        simp only [Four.menu,Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl|rfl|rfl|rfl <;> simp [a,b,c,d]
    simp [hj]
  sorted := by
    intro j y
    split <;> simp [Times,r.ha,r.ab,r.bc,r.cd]

theorem Four.cost : (F.data r).support.card = 4 := by
  have e : (F.data r).support =
      {(F.J,{F.A}),(F.J,{F.A,F.B}),(F.J,{F.A,F.C}),(F.J,{F.B,F.C})} := by
    ext ⟨j,S⟩
    simp [Report.mem,Four.data,Four.menu,and_or_left]
  obtain ⟨a,b,c,d,f,g⟩ := F.diff
  rw [e]
  simp [a,b,c,d,f,g]
end MSS.PL

