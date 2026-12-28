import MSSAudit
namespace MSS
variable {ι : Type} [DecidableEq ι] {A B C : ι} {γ : ℝ}

private theorem lowerRow {x z u a q v : ℝ} (hx : 0 < x)
    (hg : 0 < γ) (hu : γ ≤ 1) (hm : γ*x ≤ u)
    (ha : 0 < a) (hq : 0 < q) (hv : 0 < v)
    (ea : 3*a < 4*(γ*q)) (ev : 3*v < 4*(γ*q))
    (h : Mono3 (x/a) ((z-x)/q) (u/v)) : 7*x < 4*z := by
  rcases h with h|h
  · have e := (div_le_div_iff₀ ha hq).mp h.1
    have f : 3*a < 4*q := by nlinarith
    exact lt_of_mul_lt_mul_right (a := a) (by nlinarith [mul_lt_mul_of_pos_left f hx]) ha.le
  · have e := (div_le_div_iff₀ hv hq).mp h.1
    have f := mul_le_mul_of_nonneg_right hm hq.le
    exact lt_of_mul_lt_mul_right (a := v) (by nlinarith [mul_lt_mul_of_pos_left ev hx]) hv.le

private theorem upperRow {x z u a q v : ℝ} (hx : 0 < x)
    (hm : u ≤ x) (ha : 0 < a) (hq : 0 < q) (hv : 0 < v)
    (ea : 4*q < 3*a) (ev : 4*q < 3*v)
    (h : Mono3 (x/a) ((z-x)/q) (u/v)) : 4*z < 7*x := by
  rcases h with h|h
  · have e := (div_le_div_iff₀ hq hv).mp h.2
    have f := mul_le_mul_of_nonneg_right hm hq.le
    exact lt_of_mul_lt_mul_right (a := v) (by nlinarith [mul_lt_mul_of_pos_left ev hx]) hv.le
  · have e := (div_le_div_iff₀ hq ha).mp h.2
    exact lt_of_mul_lt_mul_right (a := a) (by nlinarith [mul_lt_mul_of_pos_left ea hx]) ha.le

def Near (x y : ℝ) := y-1/32 < x ∧ x < y+1/32

theorem robust8 (t : Trio A B C) (hg : 0 < γ) (hu : γ ≤ 1) :
    ∃ V, Gain γ V ∧ Ordered8 V A B C ∧
    ∀ a b c d e f g h : ℝ, Near a 1 → Near b (1+1/γ) → Near c (2+1/γ) →
      Near d 1 → Near e (3/2) → Near f (5/2) → Near g 1 → Near h 2 →
      (0 < a ∧ a < b ∧ b < c ∧ 0 < d ∧ d < e ∧ e < f ∧ 0 < g ∧ g < h) ∧
      ¬ ∃ W, Gain γ W ∧ Ordered8 W A B C ∧
        Mono3 (W {B}/a) ((W {C}-W {B})/(b-a)) ((W {B,C}-W {C})/(c-b)) ∧
        Mono3 (W {A}/d) ((W {C}-W {A})/(e-d)) ((W {A,C}-W {C})/(f-e)) := by
  obtain ⟨V,k,o⟩ := (eight t hg hu).1
  refine ⟨V,k,o,?_⟩
  rintro a b c d e f g h ⟨a₁,a₂⟩ ⟨b₁,b₂⟩ ⟨c₁,c₂⟩ ⟨d₁,d₂⟩ ⟨e₁,e₂⟩ ⟨f₁,f₂⟩ ⟨g₁,g₂⟩ ⟨h₁,h₂⟩
  have j : 1 ≤ 1/γ := (one_le_div hg).mpr hu
  constructor
  · exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,
      by linarith,by linarith⟩
  rintro ⟨W,w,ord,r,s⟩
  have x : 0 < W {A} := by simpa [Marg,w.zero] using w.pos A ∅ (by simp)
  have u := w.sub A ∅ {C} (by simp) (by simp [t.ac])
  simp [Marg,w.zero] at u
  have L : 15/16 < γ*(b-a) := by
    have m := mul_lt_mul_of_pos_left (show 1/γ-1/16 < b-a by linarith) hg
    have eq : γ*(1/γ) = 1 := by rw [one_div,mul_inv_cancel₀ hg.ne']
    nlinarith
  have lr := lowerRow (x.trans ord.1) hg hu (w.floor B {C} (by simp [t.bc]))
    (show 0 < a by linarith) (show 0 < b-a by linarith) (show 0 < c-b by linarith)
    (by linarith) (by linarith) r
  have ur := upperRow x (show W {A,C}-W {C} ≤ W {A} by linarith)
    (show 0 < d by linarith) (show 0 < e-d by linarith) (show 0 < f-e by linarith)
    (by linarith) (by linarith) s
  linarith [ord.1]
#check robust8
#print axioms robust8
end MSS
