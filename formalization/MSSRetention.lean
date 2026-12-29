import MSSFour

namespace MSS
variable {ι : Type} [DecidableEq ι] {A B C : ι} {γ a q p v ρ : ℝ}

/-- The same valuation supplies both the four secants and the local marginal. -/
def Retains (A B C : ι) (γ a q p v ρ : ℝ) :=
  ∃ W : Finset ι → ℝ, Gain γ W ∧
    0 < W {A} ∧ W {A} < W {A,B} ∧ W {A,B} < W {A,C} ∧ W {A,C} < W {B,C} ∧
    Down (W {A}/a) ((W {A,B}-W {A})/q) ((W {A,C}-W {A,B})/p) ((W {B,C}-W {A,C})/v) ∧
    Marg W A {B,C} = ρ * W {A}

theorem retention_iff (t : Trio A B C) (ha : 0 < a) (hq : 0 < q) (hp : 0 < p)
    (hv : 0 < v) (hu : γ ≤ 1) :
    Retains A B C γ a q p v ρ ↔ 0 < ρ ∧ ρ ≤ 1 ∧ γ ≤ ρ ∧ ρ < q/a := by
  constructor
  · rintro ⟨W,h,x,_,_,z,⟨s,_⟩,e⟩
    have hn : A ∉ ({B,C} : Finset ι) := by simp [t.ab,t.ac]
    have u := h.sub A ∅ {B,C} (by simp) hn
    rw [e, Marg, h.zero, sub_zero] at u
    change ρ * W {A} ≤ W {A} at u
    have l := h.floor A {B,C} hn
    have m := h.pos A {B,C} hn
    rw [e] at l m
    have b := h.sub B {A} {A,C} (by simp) (by simp [t.ab.symm,t.bc])
    unfold Marg at b e
    rw [show ({B,A,C} : Finset ι) = {A,B,C} by ext; simp; tauto,
        show ({B,A} : Finset ι) = {A,B} by ext; simp; tauto] at b
    have k := key t h
    refine ⟨by nlinarith,by nlinarith,le_of_mul_le_mul_right l x,(lt_div_iff₀ ha).mpr ?_⟩
    exact (necessary (γ := ρ) (v := v) ha x (sub_pos.mpr z) k.1 (by linarith) hq).2
      ((div_le_div_iff₀ hq ha).mp s)
  · rintro ⟨hr,hr1,hl,he⟩
    obtain ⟨y,h1,h2⟩ := exists_between (max_lt ((lt_div_iff₀ ha).mp he)
      (show q-v < q by linarith))
    obtain ⟨hy,hv'⟩ := max_lt_iff.mp h1
    let r := y / ρ
    have eq : ρ * r = y := mul_div_cancel₀ _ hr.ne'
    have ar : a < r := (lt_div_iff₀ hr).mpr (by linarith)
    have rp := ha.trans ar
    have gr : γ*r ≤ y := (mul_le_mul_of_nonneg_right hl rp.le).trans_eq eq
    have pair : Pair γ q p r y := by
      refine ⟨rp, (mul_pos hr ha).trans hy, by nlinarith, h2, gr, ?_⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ q+p-y by linarith)]
    obtain ⟨e,f,g,k⟩ := levels t q p r y
    refine ⟨offer A B C q p r y,offer_gain t hq hp hu pair,?_,?_,?_,?_,?_,?_⟩
    · rwa [e]
    · rw [e,f]; linarith
    · rw [f,g]; linarith
    · rw [g,k]; linarith
    · rw [e,f,g,k,add_sub_cancel_left,add_sub_cancel_left,add_sub_cancel_left,
          div_self hq.ne',div_self hp.ne']
      exact ⟨(one_le_div ha).mpr ar.le,le_rfl,(div_le_one hv).mpr (by linarith)⟩
    · rw [e,eq]
      simp [Marg,offer,Finset.sum_insert (show A ∉ ({B,C} : Finset ι) by simp [t.ab,t.ac]),
        t.ab,t.ac,weight]

theorem fourth_iff (t : Trio A B C) (ha : 0 < a) (hq : 0 < q) (hp : 0 < p)
    (hv : 0 < v) (hg : 0 ≤ γ) (hu : γ ≤ 1) :
    (Fits A B C γ a q p v Up ∨ Fits A B C γ a q p v Down) ↔ v < q ∨ γ*a < q := by
  obtain ⟨x,y,_⟩ := four t ha hq hp hv hg hu
  rw [x,y]

theorem cutoff (t : Trio A B C) {b c d : ℝ} (ha : 0 < a) (hb : a < b) (hc : b < c)
    (hg : 0 ≤ γ) (hu : γ ≤ 1) (bound : b-a ≤ γ*a)
    (fit : c < d → Fits A B C γ a (b-a) (c-b) (d-c) Up ∨
      Fits A B C γ a (b-a) (c-b) (d-c) Down) : d < c+(b-a) := by
  by_cases hd : c < d
  · rcases (fourth_iff t ha (sub_pos.mpr hb) (sub_pos.mpr hc) (sub_pos.mpr hd) hg hu).mp
      (fit hd) with h|h <;> linarith
  · linarith

end MSS
#check MSS.cutoff
#print axioms MSS.cutoff
#check MSS.retention_iff
#print axioms MSS.retention_iff
#check MSS.fourth_iff
#print axioms MSS.fourth_iff
