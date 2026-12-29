import MSSPrice
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace MSS.Posted
open MeasureTheory

theorem integratedShare (T u w h k : ℝ) :
    ((T-k) * ∫ b in u..w, (b-u)*(h-b)) / (T^4/24) = share T u w h k := by
  let F := fun b : ℝ => (h-u)/2*(b-u)^2 - (1/3:ℝ)*(b-u)^3
  have der (b : ℝ) : HasDerivAt F ((b-u)*(h-b)) b := by
    have d := (hasDerivAt_id' b).sub_const u
    apply (((d.pow 2).const_mul ((h-u)/2)).sub ((d.pow 3).const_mul (1/3:ℝ))).congr_deriv
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => der x)
    ((show Continuous (fun b : ℝ => (b-u)*(h-b)) by fun_prop).intervalIntegrable _ _)]
  unfold F share
  rw [div_div_eq_mul_div]
  ring

theorem simplex {γ e T a q p v : ℝ} (hg : 0 < γ) (he : 0 ≤ e) :
    (e < a ∧ 2*e < q ∧ 2*e < p ∧ 2*e < v ∧ a+q+p+v+e < T ∧
     q+2*e ≤ γ*(a-e) ∧ q+2*e ≤ v-2*e) ↔
    ∃ x z y r : ℝ, 0 < x ∧ 0 < z ∧ 0 ≤ y ∧ 0 ≤ r ∧
      q = 2*e+x ∧ p = 2*e+z ∧ a = e+(4*e+x)/γ+y ∧ v = 6*e+x+r ∧
      (2+1/γ)*x+z+y+r < T-(12+4/γ)*e := by
  have identity (x : ℝ) : (4*e+x)/γ = (4/γ)*e+(1/γ)*x := by ring
  constructor
  · rintro ⟨_,b,c,_,d,f,g⟩
    have u := (div_le_iff₀ hg).mpr (show (4*e+(q-2*e)) ≤ (a-e)*γ by linarith)
    refine ⟨q-2*e,p-2*e,a-e-(4*e+(q-2*e))/γ,v-6*e-(q-2*e),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals linarith [identity (q-2*e)]
  · rintro ⟨x,z,y,r,hx,hz,hy,hr,rfl,rfl,rfl,rfl,b⟩
    have d := div_pos (show 0 < 4*e+x by linarith) hg
    have j := div_mul_cancel₀ (4*e+x) hg.ne'
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    all_goals linarith [identity x,mul_nonneg hg.le hy]

theorem slice {H : ℝ} (hH : 0 < H) (L : ℝ) :
    (∫ x in (0:ℝ)..L/H, (L-H*x)^3/6) = L^4/(24*H) := by
  let F := fun x : ℝ => (-(1/(24*H)))*(L-H*x)^4
  have der (x : ℝ) : HasDerivAt F ((L-H*x)^3/6) x := by
    have d := ((hasDerivAt_id' x).const_mul H).const_sub L
    apply ((d.pow 4).const_mul (-(1/(24*H)))).congr_deriv
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => der x)
    ((show Continuous (fun x : ℝ => (L-H*x)^3/6) by fun_prop).intervalIntegrable _ _)]
  unfold F
  rw [mul_div_cancel₀ L hH.ne']
  ring

theorem robustShare {γ T : ℝ} (hg : 0 < γ) (ht : 0 < T) (e : ℝ) :
    let H := 2+1/γ
    let L := max (T-(12+4/γ)*e) 0
    (∫ x in (0:ℝ)..L/H, (L-H*x)^3/6) / (T^4/24) =
      1/H * (max (1-(12+4/γ)*e/T) 0)^4 := by
  intro H L
  have hp : 0 < H := by unfold H; positivity
  have eq : max (1-(12+4/γ)*e/T) 0 = L/T := by
    unfold L
    rw [← max_div_div_right ht.le,zero_div,sub_div,div_self ht.ne']
  rw [slice hp,eq]
  field_simp

theorem detected {ι : Type} [DecidableEq ι] {A B C : ι} {γ u w h k a b c d : ℝ}
    (t : Trio A B C) (hu : 0 < u) (hw : u < w) (hh : w < h) (hk : h < k)
    (hg : 0 ≤ γ) (ho : γ ≤ 1) (i j l m : Bool)
    (ia : Choice i a u) (jb : Choice j b w) (lc : Choice l c h) (md : Choice m d k)
    (na : a ≠ u) (nb : b ≠ w) (nc : c ≠ h) (nd : d ≠ k) :
    ¬ Null A B C γ u w h k i j l m ↔
      (u < a ∧ b < w ∧ c < h ∧ k < d) ∧ w-u ≤ k-h ∧ w-u ≤ γ*u := by
  have yes {v p : ℝ} {s : Bool} (e : Choice s v p) (n : v ≠ p) : s = true ↔ p < v := by
    rcases lt_or_gt_of_ne n with z|z <;> cases s <;> simp [Choice] at e ⊢ <;> linarith
  have no {v p : ℝ} {s : Bool} (e : Choice s v p) (n : v ≠ p) : s = false ↔ v < p := by
    rcases lt_or_gt_of_ne n with z|z <;> cases s <;> simp [Choice] at e ⊢ <;> linarith
  rw [binary_iff t hu hw hh hk hg ho,yes ia na,no jb nb,no lc nc,yes md nd]

end MSS.Posted
#check MSS.Posted.integratedShare
#print axioms MSS.Posted.integratedShare
#check MSS.Posted.simplex
#print axioms MSS.Posted.simplex
#check MSS.Posted.slice
#print axioms MSS.Posted.slice
#check MSS.Posted.robustShare
#print axioms MSS.Posted.robustShare
#check MSS.Posted.detected
#print axioms MSS.Posted.detected
