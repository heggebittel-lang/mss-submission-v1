import MSSRetention
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MSS.Posted
variable {ι : Type} [DecidableEq ι] {A B C : ι} {γ u w h k : ℝ}

def Choice (b : Bool) (x y : ℝ) := if b then y ≤ x else x ≤ y

/-- Heights at the four prices, without imposing any order on gift utilities. -/
def Null (A B C : ι) (γ u w h k : ℝ) (i j l m : Bool) :=
  ∃ (W : Finset ι → ℝ) (a b c d : ℝ), Gain γ W ∧
    0 < a ∧ a < b ∧ b < c ∧ c < d ∧
    (Up (a/u) ((b-a)/(w-u)) ((c-b)/(h-w)) ((d-c)/(k-h)) ∨
     Down (a/u) ((b-a)/(w-u)) ((c-b)/(h-w)) ((d-c)/(k-h))) ∧
    Choice i (W {A}) a ∧ Choice j (W {A,B}) b ∧
    Choice l (W {A,C}) c ∧ Choice m (W {B,C}) d

theorem target (t : Trio A B C) (hu : 0 < u) (hw : u < w) (hh : w < h) (hk : h < k)
    (hg : 0 ≤ γ) (ho : γ ≤ 1) :
    ¬ Null A B C γ u w h k true false false true ↔ w-u ≤ k-h ∧ w-u ≤ γ*u := by
  constructor
  · intro hn
    by_contra! bad
    have e : k-h < w-u ∨ γ*u < w-u := by
      by_cases e : w-u ≤ k-h
      · exact .inr (bad e)
      exact .inl (lt_of_not_ge e)
    apply hn
    rcases (fourth_iff t hu (sub_pos.mpr hw) (sub_pos.mpr hh) (sub_pos.mpr hk) hg ho).mpr e
      with ⟨W,g,a,b,c,d,s⟩|⟨W,g,a,b,c,d,s⟩
    · exact ⟨W,_,_,_,_,g,a,b,c,d,.inl s,le_rfl,le_rfl,le_rfl,le_rfl⟩
    · exact ⟨W,_,_,_,_,g,a,b,c,d,.inr s,le_rfl,le_rfl,le_rfl,le_rfl⟩
  · rintro ⟨x,y⟩ ⟨W,a,b,c,d,g,ha,_,_,hd,s,i,j,l,m⟩
    simp only [Choice, if_true, Bool.false_eq_true, if_false] at i j l m
    obtain ⟨r,z⟩ := key t g
    have f : d-c < b-a := by linarith
    have p : γ*a < b-a := by linarith [mul_le_mul_of_nonneg_left i hg]
    rcases s with ⟨_,s,e⟩|⟨s,_⟩
    · have z' := (div_le_div_iff₀ (sub_pos.mpr hw) (sub_pos.mpr hk)).mp (s.trans e)
      nlinarith [mul_le_mul_of_nonneg_left x (sub_pos.mpr hd).le,
        mul_lt_mul_of_pos_right f (sub_pos.mpr hk)]
    · have z' := (div_le_div_iff₀ (sub_pos.mpr hw) hu).mp s
      nlinarith [mul_le_mul_of_nonneg_right y ha.le,mul_lt_mul_of_pos_right p hu]

private theorem additive (t : Trio A B C) (ho : γ ≤ 1) {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ∃ W : Finset ι → ℝ, Gain γ W ∧ W {A} = x ∧ W {A,B} = x+y ∧ W {A,C} = x+z ∧ W {B,C} = y+z := by
  let f := fun i : ι => if i = A then x else if i = B then y else if i = C then z else 1
  let W := fun S : Finset ι => ∑ i ∈ S, f i
  have pos (i : ι) : 0 < f i := by unfold f; split_ifs <;> linarith
  have e (i : ι) (S : Finset ι) (n : i ∉ S) : Marg W i S = f i := by
    simp [Marg,W,Finset.sum_insert n]
  refine ⟨W,⟨by simp [W],fun i S n => (e i S n).symm ▸ pos i,?_,?_⟩,?_⟩
  · intro i S T st n
    rw [e i T n,e i S (fun a => n (st a))]
  · intro i S n
    rw [e i S n,show W {i} = f i by simp [W]]
    nlinarith [pos i]
  · simp [W,f,t.ab,t.ac,t.bc,t.ab.symm,t.ac.symm,t.bc.symm]

private theorem first (i : Bool) (hu : 0 < u) (hw : u < w) :
    ∃ x : ℝ, 0 < x ∧ x < w ∧ Choice i x u := by
  cases i
  · exact ⟨u/2,by linarith,by linarith,show u/2 ≤ u by linarith⟩
  · exact ⟨u,hu,hw,le_rfl⟩

private theorem middle (i : Bool) {x p : ℝ} (hx : 0 < x) (hp : x < p) (hk : p < k) :
    ∃ y : ℝ, 0 < y ∧ Choice i (x+y) p ∧ (i = true → k < y) := by
  cases i
  · exact ⟨p-x,by linarith,show x+(p-x) ≤ p by linarith,by simp⟩
  · exact ⟨k+1,by linarith,show p ≤ x+(k+1) by linarith,by intro; linarith⟩

theorem other (t : Trio A B C) (hu : 0 < u) (hw : u < w) (hh : w < h) (hk : h < k)
    (ho : γ ≤ 1) (i j l m : Bool) (ne : ¬(i = true ∧ j = false ∧ l = false ∧ m = true)) :
    Null A B C γ u w h k i j l m := by
  have e := (hu.trans hw).trans hh
  have f := e.trans hk
  by_cases special : i = false ∧ j = false ∧ l = false ∧ m = true
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := special
    obtain ⟨W,g,a,b,c,d⟩ := additive t ho (show (0:ℝ) < u/8 by linarith)
      (show (0:ℝ) < 3*u/4 by linarith) (show (0:ℝ) < 3*u/4 by linarith)
    let s := u/(4*k)
    have sp : 0 < s := div_pos hu (by linarith)
    have so : s ≤ 1 := (div_le_one (by linarith : 0 < 4*k)).mpr (by linarith)
    have sk : s*k = u/4 := by unfold s; field_simp
    have slope (x y : ℝ) (z : x < y) : (u+s*(y-u)-(u+s*(x-u)))/(y-x) = s := by
      apply (div_eq_iff (sub_pos.mpr z).ne').mpr; ring
    refine ⟨W,u,u+s*(w-u),u+s*(h-u),u+s*(k-u),g,hu,?_,?_,?_,.inr ?_,?_,?_,?_,?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · have v := slope u w hw
      rw [sub_self,mul_zero,add_zero] at v
      rw [v,slope w h hh,slope h k hk,div_self hu.ne']
      exact ⟨so,le_rfl,le_rfl⟩
    all_goals (simp [Choice,a,b,c,d]; nlinarith)
  obtain ⟨x,hx,xw,ix⟩ := first i hu hw
  obtain ⟨y,hy,jy,ky⟩ := middle j hx xw (hh.trans hk)
  obtain ⟨z,hz,lz,kz⟩ := middle l hx (xw.trans hh) hk
  obtain ⟨W,g,a,b,c,d⟩ := additive t ho hx hy hz
  let D := if m then k else k+y+z
  have kd : k ≤ D := by unfold D; split <;> linarith
  refine ⟨W,u,w,h,D,g,hu,hw,hh,hk.trans_le kd,.inl ?_,a.symm ▸ ix,?_,?_,?_⟩
  · rw [div_self hu.ne',div_self (sub_pos.mpr hw).ne',div_self (sub_pos.mpr hh).ne']
    exact ⟨le_rfl,le_rfl,(one_le_div (sub_pos.mpr hk)).mpr (by linarith)⟩
  · rwa [b]
  · rwa [c]
  · rw [d]
    cases m
    · simp [Choice,D]; linarith
    · have r : j = true ∨ l = true := by
        cases i <;> cases j <;> cases l <;> simp_all
      simp [Choice,D]
      rcases r with r|r
      · linarith [ky r]
      · linarith [kz r]

theorem binary_iff (t : Trio A B C) (hu : 0 < u) (hw : u < w) (hh : w < h) (hk : h < k)
    (hg : 0 ≤ γ) (ho : γ ≤ 1) (i j l m : Bool) :
    ¬ Null A B C γ u w h k i j l m ↔
    (i = true ∧ j = false ∧ l = false ∧ m = true) ∧ w-u ≤ k-h ∧ w-u ≤ γ*u := by
  by_cases r : i = true ∧ j = false ∧ l = false ∧ m = true
  · rw [and_iff_right r]
    obtain ⟨rfl,rfl,rfl,rfl⟩ := r
    exact target t hu hw hh hk hg ho
  · simp [r,other t hu hw hh hk ho i j l m r]

end MSS.Posted
#check MSS.Posted.binary_iff
#print axioms MSS.Posted.binary_iff
