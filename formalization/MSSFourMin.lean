import MSSMenu
namespace MSS.PL
open Three Set
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable (F : Four ι) (r : Times4) {γ : ℝ}

omit [Fintype ι] in
theorem Four.attain (hg : 0 ≤ γ) (hu : γ ≤ 1) (l : r.b-r.a ≤ γ*r.a)
    (v : r.b-r.a ≤ r.d-r.c) :
    Permitted (F.data r) γ False ∧ ¬ Permitted (F.data r) γ True := by
  have q := sub_pos.mpr r.ab
  have p := sub_pos.mpr r.bc
  have w := sub_pos.mpr r.cd
  obtain ⟨A,B,C,D⟩ := F.answers r
  constructor
  · obtain ⟨W,k,x,y,z,t,_⟩ := (four F.t r.ha q p w hg hu).2.2
    let ps := [(r.a,W {F.A}),(r.b,W {F.A,F.B}),(r.c,W {F.A,F.C}),(r.d,W {F.B,F.C})]
    have h : Test 0 ps := by
      simp [ps,Test,strictPoints,Run,start,r.ha,r.ab,r.bc,r.cd,x,y,z,t]
    obtain ⟨L,c,m,_⟩ := construct h
    refine ⟨W,fun _ => L,k,fun _ => ⟨c,fun e => e.elim⟩,?_⟩
    rintro j S a ⟨_,i,rfl⟩
    simp only [Four.menu,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with rfl|rfl|rfl|rfl
    · rw [A]; exact m (r.a,W {F.A}) (by simp [ps])
    · rw [B]; exact m (r.b,W {F.A,F.B}) (by simp [ps])
    · rw [C]; exact m (r.c,W {F.A,F.C}) (by simp [ps])
    · rw [D]; exact m (r.d,W {F.B,F.C}) (by simp [ps])
  · rintro ⟨W,L,k,g,o⟩
    have a := o F.J {F.A} r.a ⟨rfl,by simp [Four.menu],A.symm⟩
    have b := o F.J {F.A,F.B} r.b ⟨rfl,by simp [Four.menu],B.symm⟩
    have c := o F.J {F.A,F.C} r.c ⟨rfl,by simp [Four.menu],C.symm⟩
    have d := o F.J {F.B,F.C} r.d ⟨rfl,by simp [Four.menu],D.symm⟩
    have hb := r.ha.trans r.ab
    have hc := hb.trans r.bc
    have hd := hc.trans r.cd
    have z := (g F.J).1.2.1 hc.le hd.le r.cd
    rw [c,d] at z
    obtain ⟨lo,hi⟩ := forced_peak F.t r.ha q w l v k z
    rcases (g F.J).2 trivial with cv|cc
    · have i := cv.slope_mono_adjacent r.ha.le hc.le r.ab r.bc
      have j := cv.slope_mono_adjacent hb.le hd.le r.bc r.cd
      rw [a,b,c] at i
      rw [b,c,d] at j
      exact hi.not_ge (i.trans j)
    have i := cc.slope_anti_adjacent (le_refl (0:ℝ)) hb.le r.ha r.ab
    rw [a,b,(g F.J).1.2.2.1,sub_zero,sub_zero] at i
    exact lo.not_ge i

def RejectSizes (ι : Type) [DecidableEq ι] [Fintype ι] (γ : ℝ) : Set ℕ :=
  {n | ∃ D : Report ι, D.support.card = n ∧ Permitted D γ False ∧ ¬ Permitted D γ True}

include F in
theorem fourMinimum (hg : 0 < γ) (hu : γ ≤ 1) : IsLeast (RejectSizes ι γ) 4 := by
  let t : Times4 := ⟨1,1+γ,2+γ,4+γ,by linarith,by linarith,by linarith,by linarith⟩
  refine ⟨⟨F.data t,F.cost t,F.attain t hg.le hu ?_ ?_⟩,?_⟩
  · dsimp [t]; linarith
  · dsimp [t]; linarith
  rintro n ⟨D,rfl,h,k⟩
  by_contra! e
  exact k (threeLower D hu (by omega) h)

theorem fourGoods (n : ℕ) (hn : 4 ≤ n) (hg : 0 < γ) (hu : γ ≤ 1) :
    IsLeast (RejectSizes (Fin n) γ) 4 := by
  let f : Four (Fin n) :=
    ⟨⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,
      ⟨by simp,by simp,by simp⟩,by simp,by simp,by simp⟩
  exact fourMinimum f hg hu

theorem openFour (hg : 0 < γ) (hu : γ ≤ 1)
    (a : 1-γ/16 < r.a ∧ r.a < 1+γ/16)
    (b : 1+γ/2-γ/16 < r.b ∧ r.b < 1+γ/2+γ/16)
    (c : 2+γ/2-γ/16 < r.c ∧ r.c < 2+γ/2+γ/16)
    (d : 4+γ/2-γ/16 < r.d ∧ r.d < 4+γ/2+γ/16) :
    (F.data r).support.card = 4 ∧ Permitted (F.data r) γ False ∧ ¬ Permitted (F.data r) γ True := by
  exact ⟨F.cost r,F.attain r hg.le hu (by nlinarith [mul_lt_mul_of_pos_left a.1 hg]) (by linarith)⟩

theorem openCoordinates (hg : 0 < γ) (hu : γ ≤ 1)
    {a b c d : ℝ}
    (ha : 1-γ/16 < a ∧ a < 1+γ/16)
    (hb : 1+γ/2-γ/16 < b ∧ b < 1+γ/2+γ/16)
    (hc : 2+γ/2-γ/16 < c ∧ c < 2+γ/2+γ/16)
    (hd : 4+γ/2-γ/16 < d ∧ d < 4+γ/2+γ/16) :
    ∃ t : Times4, t.a = a ∧ t.b = b ∧ t.c = c ∧ t.d = d ∧
      (F.data t).support.card = 4 ∧ Permitted (F.data t) γ False ∧ ¬ Permitted (F.data t) γ True := by
  let t : Times4 := ⟨a,b,c,d,by linarith,by linarith,by linarith,by linarith⟩
  exact ⟨t,rfl,rfl,rfl,rfl,openFour F t hg hu ha hb hc hd⟩

def Implemented (D : Report ι) (γ : ℝ) (P : Prop) :=
  ∃ (W : Finset ι → ℝ) (L : ι → ℝ → ℝ) (u : (ι → ℝ) → ℝ),
    Gain γ W ∧ (∀ i, Good P (L i)) ∧ Continuous u ∧ StrictMono u ∧ u 0 = 0 ∧
    (∀ S j, j ∉ S → ∀ t : ℝ, 0 ≤ t → u (Utility.trade S j t) = W S - L j t) ∧
    ∀ j S t, D.asks j S t → u (Utility.trade S j t) = 0

theorem implemented_iff (D : Report ι) (γ : ℝ) (P : Prop) :
    Implemented D γ P ↔ Permitted D γ P := by
  constructor
  · rintro ⟨W,L,u,k,g,_,_,_,m,o⟩
    refine ⟨W,L,k,g,?_⟩
    intro j S a e
    obtain ⟨_,n,p⟩ := D.legal _ _ _ e
    exact (sub_eq_zero.mp ((m S j n a p.le).symm.trans (o j S a e))).symm
  · rintro ⟨W,L,k,g,o⟩
    obtain ⟨u,c,s,z,m⟩ := Utility.implementation (W := W) (L := L)
      (fun i S hi => sub_pos.mp (k.pos i S hi)) k.zero
      (fun j => (g j).1.2.2.1) (fun j => (g j).1.1) (fun j => (g j).1.2.1)
    refine ⟨W,L,u,k,g,c,s,z,m,?_⟩
    intro j S a e
    obtain ⟨_,n,p⟩ := D.legal _ _ _ e
    rw [m S j n a p.le,o j S a e,sub_self]

theorem exactFour (n : ℕ) (hn : 4 ≤ n) (hg : 0 < γ) (hu : γ ≤ 1) :
    IsLeast {q : ℕ | ∃ D : Report (Fin n), D.support.card = q ∧
      Implemented D γ False ∧ ¬ Implemented D γ True} 4 := by
  simp_rw [implemented_iff]
  exact fourGoods n hn hg hu
end MSS.PL
