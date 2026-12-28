import MSSFinal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.Finite
namespace MSS.Space
open Filter Real PL

noncomputable def scale (σ k x : ℝ) := σ * (exp (k*(σ*x))-1)

theorem zero (σ k : ℝ) : scale σ k 0 = 0 := by simp [scale]

theorem increasing {σ k : ℝ} (s : σ = 1 ∨ σ = -1) (h : 0 < k) :
    StrictMono (scale σ k) := by
  intro a b l
  rcases s with rfl|rfl
  · simpa [scale] using exp_lt_exp.mpr (mul_lt_mul_of_pos_left l h)
  · simpa [scale] using exp_lt_exp.mpr (mul_lt_mul_of_pos_left (neg_lt_neg l) h)

theorem big {x y : ℝ} (lt : x < y) (A B : ℝ) (hb : 0 < B) :
    ∀ᶠ k : ℝ in atTop, A * exp (k*x) ≤ B * (exp (k*y) - exp (k*x)) := by
  filter_upwards [eventually_ge_atTop ((A/B)/(y-x))] with k hk
  have l := (div_le_iff₀ (sub_pos.mpr lt)).mp hk
  have m := (div_le_iff₀ hb).mp l
  have e := mul_le_mul_of_nonneg_right (add_one_le_exp (k*(y-x))) hb.le
  have u : A ≤ (exp (k*(y-x))-1)*B := by linarith
  have z := mul_le_mul_of_nonneg_right u (exp_pos (k*x)).le
  have v : exp (k*(y-x))*exp (k*x) = exp (k*y) := by rw [← exp_add]; congr 1; ring
  nlinarith [congrArg (fun t => t*B) v]

theorem adjacent {a b c x y z σ : ℝ} (ab : a < b) (bc : b < c)
    (xy : x < y) (yz : y < z) (s : σ = 1 ∨ σ = -1) :
    ∀ᶠ k : ℝ in atTop, σ*((scale σ k y-scale σ k x)/(b-a)) ≤
      σ*((scale σ k z-scale σ k y)/(c-b)) := by
  rcases s with rfl|rfl
  · filter_upwards [big yz (c-b) (b-a) (sub_pos.mpr ab)] with k h
    simp only [one_mul,scale]
    apply (div_le_div_iff₀ (sub_pos.mpr ab) (sub_pos.mpr bc)).mpr
    nlinarith [mul_pos (sub_pos.mpr bc) (exp_pos (k*x))]
  · filter_upwards [big (neg_lt_neg xy) (b-a) (c-b) (sub_pos.mpr bc)] with k h
    simp only [scale,neg_one_mul,neg_le_neg_iff]
    apply (div_le_div_iff₀ (sub_pos.mpr bc) (sub_pos.mpr ab)).mpr
    nlinarith [mul_pos (sub_pos.mpr ab) (exp_pos (k*(-z)))]

theorem run {σ : ℝ} (s : σ = 1 ∨ σ = -1) (L : ℝ → ℝ) (h : Loss L)
    (a b : ℝ) (ha : 0 ≤ a) (ab : a < b) (ts : List ℝ)
    (ord : Times b (ts.map (fun t => (t,L t)))) :
    ∀ᶠ k : ℝ in atTop, Run σ b (scale σ k (L b))
      ((scale σ k (L b)-scale σ k (L a))/(b-a))
      (ts.map (fun t => (t,scale σ k (L t)))) := by
  induction ts generalizing a b with
  | nil => exact Eventually.of_forall (fun _ => trivial)
  | cons c ts ih =>
    have bc : b < c := ord.1
    have hb := ha.trans ab.le
    filter_upwards [adjacent ab bc (h.2.1 ha hb ab) (h.2.1 hb (hb.trans bc.le) bc) s,
      ih b c hb bc ord.2] with k e u
    exact ⟨e,u⟩

theorem test {σ : ℝ} (s : σ = 1 ∨ σ = -1) (L : ℝ → ℝ) (h : Loss L)
    (ts : List ℝ) (ord : Times 0 (ts.map (fun t => (t,L t)))) :
    ∀ᶠ k : ℝ in atTop, Test σ (ts.map (fun t => (t,scale σ k (L t)))) := by
  have st (k : ℝ) (hk : 0 < k) (a : ℝ) (ha : 0 ≤ a) (l : List ℝ)
      (o : Times a (l.map (fun t => (t,L t)))) :
      strictPoints a (scale σ k (L a)) (l.map (fun t => (t,scale σ k (L t)))) := by
    induction l generalizing a with
    | nil => trivial
    | cons b l ih =>
      have ab : a < b := o.1
      have hb := ha.trans ab.le
      exact ⟨ab,increasing s hk (h.2.1 ha hb ab),ih b hb o.2⟩
  cases ts with
  | nil => exact Eventually.of_forall (fun _ => ⟨trivial,trivial⟩)
  | cons b ts =>
    filter_upwards [eventually_gt_atTop (0:ℝ),run s L h 0 b le_rfl ord.1 ts ord.2] with k pos r
    have q := st k pos 0 le_rfl _ ord
    rw [h.2.2.1,zero] at q r
    exact ⟨q,le_rfl,r⟩
end MSS.Space
