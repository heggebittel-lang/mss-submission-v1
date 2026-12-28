import MSSGain
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
namespace MSS.Utility
noncomputable section
variable {ι : Type} [DecidableEq ι] {W : Finset ι → ℝ}

def blend (t a b : ℝ) := (1-t)*a + t*b

private theorem both_le {t a b c d : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (ha : a ≤ c) (hb : b ≤ d) : blend t a b ≤ blend t c d :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu)) (mul_le_mul_of_nonneg_left hb ht)

private theorem both_lt {t a b c d : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (ha : a < c) (hb : b < d) : blend t a b < blend t c d := by
  unfold blend
  rcases ht.eq_or_lt with h|h
  · subst t; simpa using ha
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hu))
    (mul_lt_mul_of_pos_left hb h)

def mix (W : Finset ι → ℝ) (x : ι → ℝ) : List ι → Finset ι → ℝ
  | [], S => W S
  | i::l, S => blend (x i) (mix W x l S) (mix W x l (insert i S))

def Cube (x : ι → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1
def Inc (W : Finset ι → ℝ) := ∀ i S, i ∉ S → W S < W (insert i S)

variable {x y : ι → ℝ} {l : List ι}

theorem mix_insert (h : Inc W) (hx : Cube x) (i : ι) (ni : i ∉ l)
    (S : Finset ι) (ns : i ∉ S) : mix W x l S < mix W x l (insert i S) := by
  induction l generalizing S with
  | nil => exact h i S ns
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at ni
    simp only [mix]
    apply both_lt (hx j).1 (hx j).2 (ih ni.2 S ns)
    rw [Finset.insert_comm j i]
    exact ih ni.2 _ (by simp [ni.1,ns])

theorem mix_order (h : Inc W) (hx : Cube x) (hy : Cube y) (xy : x ≤ y)
    (nd : l.Nodup) (S : Finset ι) (dis : ∀ i ∈ l, i ∉ S) :
    mix W x l S ≤ mix W y l S ∧
    (∀ i ∈ l, x i < y i → mix W x l S < mix W y l S) := by
  induction l generalizing S with
  | nil => simp [mix]
  | cons j l ih =>
    obtain ⟨nj,nl⟩ := List.nodup_cons.mp nd
    have a := ih nl S (fun i hi => dis i (by simp [hi]))
    have b := ih nl (insert j S) (by
      intro i hi
      have ne : i ≠ j := by intro e; subst i; contradiction
      simp [ne,dis i (by simp [hi])])
    have rise := mix_insert h hy j nj S (dis j (by simp))
    have step := both_le (hx j).1 (hx j).2 a.1 b.1
    have last : blend (x j) (mix W y l S) (mix W y l (insert j S)) ≤
        blend (y j) (mix W y l S) (mix W y l (insert j S)) := by
      unfold blend
      nlinarith [mul_nonneg (sub_nonneg.mpr (xy j)) (sub_nonneg.mpr rise.le)]
    simp only [mix]
    refine ⟨step.trans last,?_⟩
    intro i hi lt
    rcases List.mem_cons.mp hi with e|e
    · subst i
      apply step.trans_lt
      unfold blend
      nlinarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr rise)]
    exact (both_lt (hx j).1 (hx j).2 (a.2 i e lt) (b.2 i e lt)).trans_le last

theorem mix_cont (W : Finset ι → ℝ) (l : List ι) (S : Finset ι) :
    Continuous (fun x => mix W x l S) := by
  induction l generalizing S with
  | nil => exact continuous_const
  | cons i l ih =>
    simp only [mix,blend]
    exact ((continuous_const.sub (continuous_apply i)).mul (ih S)).add
      ((continuous_apply i).mul (ih _))

theorem vertex (W : Finset ι → ℝ) (T S : Finset ι) (l : List ι) :
    mix W (fun i => if i ∈ T then 1 else 0) l S = W (S ∪ (T ∩ l.toFinset)) := by
  induction l generalizing S with
  | nil => simp [mix]
  | cons i l ih =>
    by_cases h : i ∈ T <;> simp [mix,blend,h,ih]
end
end MSS.Utility
