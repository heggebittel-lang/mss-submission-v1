import JProjection
namespace MSS.JMP
open PL Binary
variable {ι : Type} [DecidableEq ι] {A B C : ι} {g x y z k : ℝ}
set_option maxHeartbeats 900000

variable (F : Four ι) (r : Times4) {d b e : ℝ}

theorem extra_curve (p : 0 < d) (db : d < b) (he : 0 < e) (eb : e < r.b)
    (o : (e < r.a ∧ b < 1) ∨ (e = r.a ∧ b = 1) ∨ (r.a < e ∧ 1 < b)) :
    ∃ L, Loss L ∧ L r.a = 1 ∧ L r.b = 1+b ∧ L r.c = 2+b ∧ L r.d = 2+b+(b-d) ∧ L e = b := by
  rcases o with ⟨v,w⟩|⟨v,w⟩|⟨v,w⟩
  · let ps : List (ℝ × ℝ) := [(e,b),(r.a,1),(r.b,1+b),(r.c,2+b),(r.d,2+b+(b-d))]
    obtain ⟨L,h,f⟩ := curve (ps:=ps) (by
      simp only [ps,strictPoints]
      exact ⟨he,by linarith,v,w,r.ab,by linarith,r.bc,by linarith,r.cd,by linarith,trivial⟩)
    exact ⟨L,h,f (r.a,1) (by simp [ps]),f (r.b,1+b) (by simp [ps]),f (r.c,2+b) (by simp [ps]),
      f (r.d,2+b+(b-d)) (by simp [ps]), f (e,b) (by simp [ps])⟩
  · let ps : List (ℝ × ℝ) := [(r.a,1),(r.b,1+b),(r.c,2+b),(r.d,2+b+(b-d))]
    obtain ⟨L,h,f⟩ := curve (ps:=ps) (by
      simp only [ps,strictPoints]
      exact ⟨r.ha,zero_lt_one,r.ab,by linarith,r.bc,by linarith,r.cd,by linarith,trivial⟩)
    exact ⟨L,h,f (r.a,1) (by simp [ps]),f (r.b,1+b) (by simp [ps]),f (r.c,2+b) (by simp [ps]),
      f (r.d,2+b+(b-d)) (by simp [ps]), f (e,b) (by simp [ps,v,w])⟩
  · let ps : List (ℝ × ℝ) := [(r.a,1),(e,b),(r.b,1+b),(r.c,2+b),(r.d,2+b+(b-d))]
    obtain ⟨L,h,f⟩ := curve (ps:=ps) (by
      simp only [ps,strictPoints]
      exact ⟨r.ha,zero_lt_one,v,w,eb,by linarith,r.bc,by linarith,r.cd,by linarith,trivial⟩)
    exact ⟨L,h,f (r.a,1) (by simp [ps]),f (r.b,1+b) (by simp [ps]),f (r.c,2+b) (by simp [ps]),
      f (r.d,2+b+(b-d)) (by simp [ps]), f (e,b) (by simp [ps])⟩

def Fifth (g d e : ℝ) :=
  ∃ W L, Match F r g W L ∧ Ratio (L r.a) (L r.b) (L r.c) (L r.d) = d ∧ L e = W {F.B}

theorem fifth (lo : 0 ≤ g) (u : g ≤ 1) (he : 0 < e) :
    Fifth F r g d e ↔ e < r.b ∧ 0 < d ∧ g ≤ d ∧ (g = 1 → d = 1) ∧ (e ≤ r.a → d < 1) := by
  constructor
  · rintro ⟨W,L,h,v,w⟩
    obtain ⟨p,l,c⟩ := (sharp F r lo u).mp ⟨W,L,h,v,trivial⟩
    have b := h.1.pos F.A {F.B} (by simp [F.t.ab])
    unfold Marg at b
    refine ⟨(h.2.1.2.1.lt_iff_lt he.le (r.ha.trans r.ab).le).mp ?_,p,l,c,?_⟩
    · rw [w,← h.2.2.2.1]; linarith
    intro e'
    apply ((fifth_refusal F r lo u (d:=d)).mp ⟨W,L,h,v,?_⟩).2.2
    change W {F.B} ≤ W {F.A}
    rw [← w,h.2.2.1]
    exact h.2.1.2.1.monotoneOn he.le r.ha.le e'
  rintro ⟨eb,p,l,c,h⟩
  have makeF (b : ℝ) (db : d < b) (ub : d ≤ 1+(1-g)*b)
      (o : (e < r.a ∧ b < 1) ∨ (e = r.a ∧ b = 1) ∨ (r.a < e ∧ 1 < b)) :
      Fifth F r g d e := by
    obtain ⟨L,H,A1,B1,C1,D1,E1⟩ := extra_curve r p db he eb o
    obtain ⟨W,G,T,V⟩ := attain F.t u (x:=1) (y:=1+b) (z:=2+b) (k:=2+b+(b-d))
      zero_lt_one (by linarith) (by linarith) (by linarith)
      (by unfold Bounds; exact ⟨by linarith,by linarith,by linarith⟩)
    refine ⟨W,L,⟨G,H,by rw [A1,B1,C1,D1]; exact T⟩,?_,by rw [E1,V]; ring⟩
    rw [A1,B1,C1,D1,Ratio,div_one]; ring
  rcases lt_trichotomy e r.a with v|v|v
  · have q := h v.le
    exact makeF ((1+d)/2) (by linarith) (by nlinarith) (.inl ⟨v,by linarith⟩)
  · have q := h v.le
    exact makeF 1 q (by linarith) (.inr (.inl ⟨v,rfl⟩))
  by_cases eq : g = 1
  · exact makeF 2 (by linarith [c eq]) (by linarith [c eq]) (.inr (.inr ⟨v,by norm_num⟩))
  have gg := sub_pos.mpr (lt_of_le_of_ne u eq)
  let b := max (d+1) ((d-1)/(1-g))
  have q : d+1 ≤ b := le_max_left _ _
  have z : (d-1)/(1-g) ≤ b := le_max_right _ _
  exact makeF b (by linarith) (by linarith [(div_le_iff₀ gg).mp z]) (.inr (.inr ⟨v,by linarith⟩))
end MSS.JMP
