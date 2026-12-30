import MSSShortRows
import MSSRetention

namespace MSS.PL.Four
open Variation

variable {ι : Type} [DecidableEq ι] (F : Four ι) (r : Times4)
variable {γ σ ρ : ℝ} {W : Finset ι → ℝ}

def Ordered (W : Finset ι → ℝ) :=
  0 < W {F.A} ∧ W {F.A} < W {F.A,F.B} ∧ W {F.A,F.B} < W {F.A,F.C} ∧
    W {F.A,F.C} < W {F.B,F.C}

def Secants (W : Finset ι → ℝ) (P : ℝ → ℝ → ℝ → ℝ → Prop) :=
  P (W {F.A}/r.a) ((W {F.A,F.B}-W {F.A})/(r.b-r.a))
    ((W {F.A,F.C}-W {F.A,F.B})/(r.c-r.b)) ((W {F.B,F.C}-W {F.A,F.C})/(r.d-r.c))

def MonotoneAt (σ x y z w : ℝ) := σ*x ≤ σ*y ∧ σ*y ≤ σ*z ∧ σ*z ≤ σ*w

theorem finite (W : Finset ι → ℝ) (σ : ℝ) :
    FiniteFit (F.data r) W (fun _ => σ) ↔ F.Ordered W ∧ F.Secants r W (MonotoneAt σ) := by
  obtain ⟨A,B,C,D⟩ := F.answers r
  let ps := [(r.a,W {F.A}),(r.b,W {F.A,F.B}),(r.c,W {F.A,F.C}),(r.d,W {F.B,F.C})]
  have test : Test σ ps ↔ F.Ordered W ∧ F.Secants r W (MonotoneAt σ) := by
    simp [ps,Test,strictPoints,Run,start,Ordered,Secants,MonotoneAt,r.ha,r.ab,r.bc,r.cd]
  rw [← test]
  constructor
  · rintro ⟨Y,o,v⟩
    have a := o F.J {F.A} r.a ⟨rfl,by simp [menu],A.symm⟩
    have b := o F.J {F.A,F.B} r.b ⟨rfl,by simp [menu],B.symm⟩
    have c := o F.J {F.A,F.C} r.c ⟨rfl,by simp [menu],C.symm⟩
    have d := o F.J {F.B,F.C} r.d ⟨rfl,by simp [menu],D.symm⟩
    simpa [data,a,b,c,d,ps] using v F.J
  intro t
  obtain ⟨L,h,p,c⟩ := construct t
  apply (shared _ _ _).mpr
  refine ⟨fun _ => L,fun _ => ⟨h,c⟩,?_⟩
  rintro _ S _ ⟨_,i,rfl⟩
  simp only [menu,Finset.mem_insert,Finset.mem_singleton] at i
  rcases i with rfl|rfl|rfl|rfl
  · rw [A]; exact p (r.a,_) (by simp [ps])
  · rw [B]; exact p (r.b,_) (by simp [ps])
  · rw [C]; exact p (r.c,_) (by simp [ps])
  rw [D]; exact p (r.d,_) (by simp [ps])

variable [Fintype ι]

theorem realized (g : Gain γ W) (σ : ℝ) :
    Realized (F.data r) W (fun _ => σ) ↔ F.Ordered W ∧ F.Secants r W (MonotoneAt σ) :=
  (full _ _ (fun i S n => sub_pos.mp (g.pos i S n)) g.zero).symm.trans (F.finite r W σ)

theorem fixedUp (γ : ℝ) : Fixed (F.data r) γ 1 ↔
    MSS.Fits F.A F.B F.C γ r.a (r.b-r.a) (r.c-r.b) (r.d-r.c) Up := by
  unfold Fixed MSS.Fits
  apply exists_congr
  intro W
  apply and_congr_right
  intro g
  rw [F.realized r g]
  simp [Ordered,Secants,MonotoneAt,Up,and_assoc]

theorem fixedDown (γ : ℝ) : Fixed (F.data r) γ (-1) ↔
    MSS.Fits F.A F.B F.C γ r.a (r.b-r.a) (r.c-r.b) (r.d-r.c) Down := by
  unfold Fixed MSS.Fits
  apply exists_congr
  intro W
  apply and_congr_right
  intro g
  rw [F.realized r g]
  simp [Ordered,Secants,MonotoneAt,Down,and_assoc]

/-- Recalibration is permitted between candidate fits. Within each fit,
the very same valuation determines the observed heights and the ratio. -/
def RatioSet (γ : ℝ) : Set ℝ :=
  {ρ | ∃ W, Gain γ W ∧ Realized (F.data r) W (fun _ => -1) ∧
    Marg W F.A {F.B,F.C} = ρ * W {F.A}}

theorem ratios (hu : γ ≤ 1) :
    F.RatioSet r γ = {ρ | 0 < ρ ∧ ρ ≤ 1 ∧ γ ≤ ρ ∧ ρ < (r.b-r.a)/r.a} := by
  ext ρ
  change (∃ W, Gain γ W ∧ Realized (F.data r) W (fun _ => -1) ∧
    Marg W F.A {F.B,F.C} = ρ * W {F.A}) ↔ _
  refine Iff.trans ?_ (retention_iff F.t r.ha (sub_pos.mpr r.ab) (sub_pos.mpr r.bc)
    (sub_pos.mpr r.cd) hu)
  unfold Retains
  apply exists_congr
  intro W
  apply and_congr_right
  intro g
  rw [F.realized r g]
  simp [Ordered,Secants,MonotoneAt,Down,and_assoc]

theorem either_iff (γ : ℝ) :
    Implemented (F.data r) γ True ↔ Fixed (F.data r) γ 1 ∨ Fixed (F.data r) γ (-1) := by
  constructor
  · intro a
    obtain ⟨W,L,g,h,o⟩ := (implemented_iff _ _ _).mp a
    obtain ⟨s,u,q⟩ := (directions _).mpr ((h F.J).2 trivial)
    have ok : Fixed (F.data r) γ s := by
      apply (fixed_curve _ _ _).mpr
      refine ⟨W,fun _ => L F.J,g,fun _ => ⟨(h F.J).1,q⟩,?_⟩
      rintro j S t e
      rw [show j = F.J from e.1] at e
      exact o _ _ _ e
    rcases u with rfl|rfl
    · exact Or.inl ok
    exact Or.inr ok
  exact fun a => a.elim (Space.free_of_fixed (Or.inl rfl)) (Space.free_of_fixed (Or.inr rfl))

theorem theorem4 (hg : 0 ≤ γ) (hu : γ ≤ 1) :
    (Fixed (F.data r) γ 1 ↔ r.d-r.c < r.b-r.a) ∧
    (Fixed (F.data r) γ (-1) ↔ γ*r.a < r.b-r.a) ∧
    (¬ Implemented (F.data r) γ True ↔ r.b-r.a ≤ min (r.d-r.c) (γ*r.a)) ∧
    CurveCap (F.data r) γ 1 ∧
    F.RatioSet r γ = {ρ | 0 < ρ ∧ ρ ≤ 1 ∧ γ ≤ ρ ∧ ρ < (r.b-r.a)/r.a} := by
  obtain ⟨a,b,_⟩ := four F.t r.ha (sub_pos.mpr r.ab) (sub_pos.mpr r.bc) (sub_pos.mpr r.cd) hg hu
  have c := (F.fixedUp r γ).trans a
  have d := (F.fixedDown r γ).trans b
  refine ⟨c,d,?_,fourCap F r hg hu,F.ratios r hu⟩
  rw [either_iff,c,d,not_or,not_lt,not_lt,le_min_iff]


def Peak (W : Finset ι → ℝ) :=
  F.Secants r W (fun x y _ z => x < y ∧ z < y)

theorem peak_iff (hg : 0 ≤ γ) (hu : γ ≤ 1) :
    (∀ W, Gain γ W → Realized (F.data r) W (fun _ => 0) → F.Peak r W) ↔
      r.b-r.a ≤ min (r.d-r.c) (γ*r.a) := by
  constructor
  · intro h
    apply (F.theorem4 r hg hu).2.2.1.mp
    intro fit
    have base (W) (g : Gain γ W) (o : F.Ordered W) : F.Peak r W :=
      h W g ((F.realized r g 0).mpr ⟨o,by simp [Secants,MonotoneAt]⟩)
    rcases (F.either_iff r γ).mp fit with ⟨W,g,v⟩|⟨W,g,v⟩
    · obtain ⟨o,u⟩ := (F.realized r g 1).mp v
      simp only [Secants,MonotoneAt,one_mul] at u
      exact (base W g o).2.not_ge (u.2.1.trans u.2.2)
    obtain ⟨o,u⟩ := (F.realized r g (-1)).mp v
    simp only [Secants,MonotoneAt,neg_one_mul,neg_le_neg_iff] at u
    exact (base W g o).1.not_ge u.1
  intro k W g v
  have o := ((F.realized r g 0).mp v).1
  exact forced_peak F.t r.ha (sub_pos.mpr r.ab) (sub_pos.mpr r.cd)
    (le_min_iff.mp k).2 (le_min_iff.mp k).1 g o.2.2.2

theorem proposition4 :
    Implemented (F.data r) 1 False ∧
    (Fixed (F.data r) 1 1 ↔ r.d-r.c < r.b-r.a) ∧
    (Fixed (F.data r) 1 (-1) ↔ r.a < r.b-r.a) ∧
    (¬ Implemented (F.data r) 1 True ↔ r.b-r.a ≤ min r.a (r.d-r.c)) ∧
    (r.b-r.a ≤ min r.a (r.d-r.c) → IsLeast {k | CurveCap (F.data r) 1 k} 1) := by
  obtain ⟨a,b,c,d,_⟩ := F.theorem4 r zero_le_one le_rfl
  rw [one_mul] at b
  rw [one_mul,min_comm] at c
  exact ⟨capFit d,a,b,c,fun h => goodSpecificTurns _ (c.mpr h) d⟩

theorem reject_model (hg : 0 ≤ γ) (hu : γ ≤ 1) :
    Reject F.A F.B F.C γ r.a r.b r.c r.d ↔
      Implemented (F.data r) γ False ∧ ¬ Implemented (F.data r) γ True := by
  obtain ⟨_,_,h,c,_⟩ := F.theorem4 r hg hu
  rw [reject_iff F.t hg hu r.ha r.ab r.bc r.cd,and_iff_right (capFit c),h,le_min_iff,and_comm]

omit [Fintype ι] in
theorem ratio_endpoints (hu : γ ≤ 1) (ρ : ℝ) :
    Retains F.A F.B F.C γ 2 1 1 2 ρ ↔ 0 < ρ ∧ γ ≤ ρ ∧ ρ < 1/2 := by
  rw [retention_iff F.t (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,by linarith [h.2.2],h.2⟩⟩

end MSS.PL.Four
#check MSS.PL.Four.realized
#print axioms MSS.PL.Four.realized
#check MSS.PL.Four.theorem4
#print axioms MSS.PL.Four.theorem4
#check MSS.PL.Four.peak_iff
#print axioms MSS.PL.Four.peak_iff
#check MSS.PL.Four.proposition4
#print axioms MSS.PL.Four.proposition4
#check MSS.PL.Four.reject_model
#print axioms MSS.PL.Four.reject_model
#check MSS.PL.Four.ratio_endpoints
#print axioms MSS.PL.Four.ratio_endpoints
