import MSSBinaryFour
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MSS.Binary
open PL Three
variable {γ : ℝ}

/-- Payment 0: 1,2,12. Payment 1: 2,0,02. Payment 2: 0,1,01. -/
noncomputable def time (D : Data) : Fin 9 → ℝ :=
  ![D.d.l,D.d.r,D.d.b,D.e.l,D.e.r,D.e.b,D.f.l,D.f.r,D.f.b]

def seen (D : Data) (s : Bool) (q : Quote (Fin 9)) :=
  0 < time D q.1 ∧ reply s q.2.2 (time D q.1) q.2.1

def sizes3 (γ : ℝ) (s : Bool) : Set ℕ :=
  {n | ∃ (m : List (Quote (Fin 9))) (D : Data), m.length = n ∧
    (∀ i, 0 < time D i → i ∈ m.map Prod.fst) ∧ Behavior D γ False ∧
    (∀ q ∈ m, seen D s q) ∧ ¬ ∃ R, Behavior R γ True ∧ ∀ q ∈ m, seen R false q}

theorem lower8 (hu : γ ≤ 1) {s : Bool} {n : ℕ} (h : n ∈ sizes3 γ s) : 8 ≤ n := by
  obtain ⟨m,D,rfl,c,g,y,z⟩ := h
  have rej : D.reject γ := by
    apply (equivalence _ _).mp
    refine ⟨g,fun f => z ⟨D,f,?_⟩⟩
    intro q h
    exact ⟨(y q h).1,weak (y q h).2⟩
  let a := Finset.univ.filter (fun i => 0 < time D i)
  have sub : a ⊆ (m.map Prod.fst).toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (c i (Finset.mem_filter.mp hi).2)
  have card : a.card = D.cost := by
    unfold a
    rw [Finset.card_filter]
    simp only [Fin.sum_univ_succ,Finset.sum_empty,Finset.univ_eq_empty,add_zero,Data.cost,Row.cost,add_assoc]
    rfl
  exact (lower D hu rej).trans (card ▸ (Finset.card_le_card sub).trans
    (by simpa using (m.map Prod.fst).toFinset_card_le))

noncomputable def prices (γ : ℝ) : List (Quote (Fin 9)) :=
  [(0,1,false),(1,1+1/γ,true),(2,2+1/γ,false),
   (4,1,true),(3,3/2,false),(5,5/2,true),(6,3/2,false),(7,3/2,true)]

private theorem between0 {L : ℝ → ℝ} (g : Good True L) (hg : 0 < γ) (hu : γ ≤ 1)
    {Y Z B : ℝ} (hy : 0 < Y) (a : Y ≤ L 1) (b : L (1+1/γ) ≤ Z)
    (c : B ≤ L (2+1/γ)) (f : γ*Y ≤ B-Z) : 2*Y ≤ Z := by
  have hp := one_div_pos.mpr hg
  have m := secants g (show (0:ℝ) < 1 by norm_num) (show 1 < 1+1/γ by linarith)
    (show 1+1/γ < 2+1/γ by linarith)
  rw [show 1+1/γ-1 = 1/γ by ring,show 2+1/γ-(1+1/γ) = 1 by ring,
      div_one,div_one,one_div,div_inv_eq_mul] at m
  rw [one_div] at b c
  apply le_of_mul_le_mul_left _ hg
  rcases m with m|m <;> nlinarith [m.1,m.2,mul_le_mul_of_nonneg_left b hg.le,
    mul_le_mul_of_nonneg_left a hg.le]

private theorem between1 {L : ℝ → ℝ} (g : Good True L)
    {X Z B : ℝ} (a : L 1 ≤ X) (b : Z ≤ L (3/2)) (c : L (5/2) ≤ B)
    (f : B-Z ≤ X) : Z ≤ 3*X/2 := by
  have m := secants g (show (0:ℝ) < 1 by norm_num) (show (1:ℝ) < 3/2 by norm_num)
    (show (3:ℝ)/2 < 5/2 by norm_num)
  norm_num at m
  rcases m with m|m <;> linarith [m.1,m.2]

private theorem read {L : ℝ → ℝ} (g : Good True L) {t p x : ℝ} {y : Bool}
    (e : 0 < t → L t = x) (h : 0 < t ∧ reply false y t p) :
    if y then L p ≤ x else x ≤ L p := by
  obtain ⟨a,b⟩ := h
  rw [← e a]
  cases y <;> simp [reply] at b ⊢
  · exact g.1.2.1.monotoneOn a.le b.1.le b.2
  · exact g.1.2.1.monotoneOn b.1.le a.le b.2

theorem exclude8 (hg : 0 < γ) (hu : γ ≤ 1) :
    ¬ ∃ R, Behavior R γ True ∧ ∀ q ∈ prices γ, seen R false q := by
  rintro ⟨D,⟨W,L,_,k,g,_,_,_,_,d,e,f⟩,o⟩
  simp only [prices,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true] at o
  obtain ⟨a,b,c,i,j,l,r,s⟩ := o
  have p := k.floor 1 {2} (by decide)
  have q := k.sub 0 ∅ {2} (by simp) (by decide)
  simp only [Marg,k.zero,sub_zero] at p q
  have m := between0 (g 0) hg hu (unitPos k 1)
    (read (g 0) (y := false) d.1 a) (read (g 0) (y := true) d.2.1 b)
    (read (g 0) (y := false) d.2.2 c) p
  have n := between1 (g 1) (read (g 1) (y := true) e.2.1 i)
    (read (g 1) (y := false) e.1 j) (read (g 1) (y := true) e.2.2 l) q
  have x : W {0} ≤ L 2 (3/2) := read (g 2) (y := false) f.1 r
  have y : L 2 (3/2) ≤ W {1} := read (g 2) (y := true) f.2.1 s
  linarith [unitPos k 1]

theorem exactEight (hg : 0 < γ) (hu : γ ≤ 1) (s : Bool) :
    IsLeast (sizes3 γ s) 8 := by
  have hp := one_div_pos.mpr hg
  let D := design (1-1/64) (1+1/γ+1/64) (2+1/γ-1/64)
    (1+1/64) (3/2-1/64) (5/2+1/64) 1 2
  have fit : Behavior D γ False :=
    (openBehavior hg hu (1-1/64) (1+1/γ+1/64) (2+1/γ-1/64)
      (1+1/64) (3/2-1/64) (5/2+1/64) 1 2
      (by unfold Near; constructor <;> linarith) (by unfold Near; constructor <;> linarith)
      (by unfold Near; constructor <;> linarith) (by unfold Near; constructor <;> linarith)
      (by unfold Near; constructor <;> linarith) (by unfold Near; constructor <;> linarith)
      (by unfold Near; constructor <;> linarith) (by unfold Near; constructor <;> linarith)).2.1
  refine ⟨⟨prices γ,D,rfl,?_,fit,?_,exclude8 hg hu⟩,fun _ h => lower8 hu h⟩
  · intro i
    fin_cases i <;> norm_num [prices,time,D,design] <;> first | decide | (intro; decide)
  · have invp := inv_pos.mpr hg
    simp only [prices,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    have t0 : time D 0 = D.d.l := rfl
    have t1 : time D 1 = D.d.r := rfl
    have t2 : time D 2 = D.d.b := rfl
    have t3 : time D 3 = D.e.l := rfl
    have t4 : time D 4 = D.e.r := rfl
    have t5 : time D 5 = D.e.b := rfl
    have t6 : time D 6 = D.f.l := rfl
    have t7 : time D 7 = D.f.r := rfl
    cases s <;> simp [seen,reply,t0,t1,t2,t3,t4,t5,t6,t7] <;>
      norm_num [D,design] <;> repeat' first | constructor | linarith

end MSS.Binary
#check MSS.Binary.lower8
#print axioms MSS.Binary.lower8
#check MSS.Binary.exclude8
#print axioms MSS.Binary.exclude8
#check MSS.Binary.exactEight
#print axioms MSS.Binary.exactEight
