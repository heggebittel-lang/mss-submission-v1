import MSSGain
namespace MSS
variable {ι : Type} [DecidableEq ι] {A B C : ι} {γ a q p v : ℝ}

def Up (w x y z : ℝ) := w ≤ x ∧ x ≤ y ∧ y ≤ z
def Down (w x y z : ℝ) := x ≤ w ∧ y ≤ x ∧ z ≤ y
def Plateau (_ x y _ : ℝ) := x = y

def Fits (A B C : ι) (γ a q p v : ℝ) (R : ℝ → ℝ → ℝ → ℝ → Prop) :=
  ∃ W : Finset ι → ℝ, Gain γ W ∧
    0 < W {A} ∧ W {A} < W {A,B} ∧ W {A,B} < W {A,C} ∧ W {A,C} < W {B,C} ∧
    R (W {A}/a) ((W {A,B}-W {A})/q) ((W {A,C}-W {A,B})/p) ((W {B,C}-W {A,C})/v)

theorem realize (t : Trio A B C) (hq : 0 < q) (hp : 0 < p) (hu : γ ≤ 1)
    {r y : ℝ} (h : Pair γ q p r y) {R : ℝ → ℝ → ℝ → ℝ → Prop}
    (s : R (r/a) 1 1 ((q-y)/v)) : Fits A B C γ a q p v R := by
  obtain ⟨e,f,g,k⟩ := levels t q p r y
  refine ⟨offer A B C q p r y,offer_gain t hq hp hu h,?_,?_,?_,?_,?_⟩
  · rw [e]; exact h.1
  · rw [e,f]; linarith
  · rw [f,g]; linarith
  · rw [g,k]; linarith [h.2.2.2.1]
  · rw [e,f,g,k,add_sub_cancel_left,add_sub_cancel_left,add_sub_cancel_left,
        div_self (ne_of_gt hq),div_self (ne_of_gt hp)]
    exact s

theorem key (t : Trio A B C) {W : Finset ι → ℝ} (h : Gain γ W) :
    W {B,C}-W {A,C} < W {A,B}-W {A} ∧
    W {B,C}-W {A,C}+γ*W {A} ≤ W {A,B}-W {A} := by
  have s := h.sub B {A} {A,C} (by simp) (by simp [t.ab.symm,t.bc])
  have u := h.pos A {B,C} (by simp [t.ab,t.ac])
  have l := h.floor A {B,C} (by simp [t.ab,t.ac])
  unfold Marg at *
  rw [show ({B,A,C} : Finset ι) = {A,B,C} by ext; simp; tauto,
      show ({B,A} : Finset ι) = {A,B} by ext; simp; tauto] at s
  constructor <;> linarith

theorem four (t : Trio A B C) (ha : 0 < a) (hq : 0 < q) (hp : 0 < p)
    (hv : 0 < v) (hg : 0 ≤ γ) (hu : γ ≤ 1) :
    (Fits A B C γ a q p v Up ↔ v < q) ∧
    (Fits A B C γ a q p v Down ↔ γ*a < q) ∧ Fits A B C γ a q p v Plateau := by
  have test := pair_test ha hq hp hv hg hu
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rintro ⟨W,h,x,_,_,z,_,s,u⟩
    have k := key t h
    exact (necessary ha x (sub_pos.mpr z) k.1 k.2 hq).1
      ((div_le_div_iff₀ hq hv).mp (s.trans u))
  · intro e
    obtain ⟨r,y,h,l,u⟩ := test.1.mpr e
    exact realize t hq hp hu h ⟨(div_le_one ha).mpr l, le_rfl, (one_le_div hv).mpr u⟩
  · rintro ⟨W,h,x,_,_,z,s,_⟩
    have k := key t h
    exact (necessary (v := v) ha x (sub_pos.mpr z) k.1 k.2 hq).2
      ((div_le_div_iff₀ hq ha).mp s)
  · intro e
    obtain ⟨r,y,h,l,u⟩ := test.2.mpr e
    exact realize t hq hp hu h ⟨(one_le_div ha).mpr l, le_rfl, (div_le_one hv).mpr u⟩
  · have h : Pair γ q p (q/2) (q/2) := by
      unfold Pair
      refine ⟨by linarith,by linarith,le_rfl,by linarith,?_,?_⟩ <;> nlinarith
    exact realize t hq hp hu h rfl

def Reject (A B C : ι) (γ a b c d : ℝ) :=
  Fits A B C γ a (b-a) (c-b) (d-c) Plateau ∧
  ¬ (Fits A B C γ a (b-a) (c-b) (d-c) Up ∨ Fits A B C γ a (b-a) (c-b) (d-c) Down)

theorem reject_iff (t : Trio A B C) (hg : 0 ≤ γ) (hu : γ ≤ 1)
    {b c d : ℝ} (ha : 0 < a) (hb : a < b) (hc : b < c) (hd : c < d) :
    Reject A B C γ a b c d ↔ b-a ≤ γ*a ∧ b-a ≤ d-c := by
  obtain ⟨x,y,z⟩ := four t ha (sub_pos.mpr hb) (sub_pos.mpr hc) (sub_pos.mpr hd) hg hu
  unfold Reject
  rw [x,y,and_iff_right z,not_or,not_lt,not_lt,and_comm]
end MSS
