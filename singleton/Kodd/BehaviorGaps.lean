import Kodd.Matrix
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Kodd

open scoped BigOperators

def RationalValue (x : ℝ) : Prop := ∃ q : ℚ, x = (q : ℝ)

theorem RationalValue.add {x y : ℝ} (hx : RationalValue x) (hy : RationalValue y) :
    RationalValue (x+y) := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  exact ⟨p+q,(Rat.cast_add p q).symm⟩

theorem RationalValue.sub {x y : ℝ} (hx : RationalValue x) (hy : RationalValue y) :
    RationalValue (x-y) := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  exact ⟨p-q,(Rat.cast_sub p q).symm⟩

theorem RationalValue.div {x y : ℝ} (hx : RationalValue x) (hy : RationalValue y) :
    RationalValue (x/y) := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  exact ⟨p/q,(Rat.cast_div p q).symm⟩

noncomputable def reprofileLevel (base gap multiplier : ℝ) (k : ℕ) : ℝ :=
  base + gap * ∑ i ∈ Finset.range k, multiplier ^ i

theorem reprofileLevel_rational {b g t : ℝ} (hb : RationalValue b) (hg : RationalValue g)
    (ht : RationalValue t) (k : ℕ) : RationalValue (reprofileLevel b g t k) := by
  obtain ⟨b,rfl⟩ := hb
  obtain ⟨g,rfl⟩ := hg
  obtain ⟨t,rfl⟩ := ht
  refine ⟨b+g*(∑ i ∈ Finset.range k, t^i),?_⟩
  simp only [reprofileLevel,Rat.cast_add,Rat.cast_mul,Rat.cast_sum,Rat.cast_pow]

@[simp] theorem reprofileLevel_zero (base gap multiplier : ℝ) :
    reprofileLevel base gap multiplier 0 = base := by
  simp [reprofileLevel]

@[simp] theorem reprofileLevel_one (base gap multiplier : ℝ) :
    reprofileLevel base gap multiplier 1 = base + gap := by
  simp [reprofileLevel]

theorem reprofileLevel_sub (x g t : ℝ) {a b : ℕ} (hab : a ≤ b) :
    reprofileLevel x g t b - reprofileLevel x g t a = g * ∑ i ∈ Finset.Ico a b, t^i := by
  rw [Finset.sum_Ico_eq_sub _ hab, reprofileLevel, reprofileLevel]
  ring

private theorem pow_le_intervalSum {t : ℝ} (ht : 0 < t) {a b i : ℕ} (hi : i ∈ Finset.Ico a b) :
    t^i ≤ ∑ j ∈ Finset.Ico a b, t^j :=
  Finset.single_le_sum (fun j _ => (pow_pos ht j).le) hi

private theorem intervalSum_le {t M : ℝ} {a b N : ℕ} (hM : 0 ≤ M)
    (hN : b ≤ N) (hp : ∀ i ∈ Finset.Ico a b, t^i ≤ M) :
    (∑ i ∈ Finset.Ico a b, t^i) ≤ (N : ℝ)*M := by
  calc
    _ ≤ ∑ _i ∈ Finset.Ico a b, M := Finset.sum_le_sum hp
    _ = (((Finset.Ico a b).card : ℕ) : ℝ) * M := by simp
    _ ≤ (N : ℝ)*M := by
      apply mul_le_mul_of_nonneg_right _ hM
      exact_mod_cast (show (Finset.Ico a b).card ≤ N by simp only [Nat.card_Ico]; omega)

theorem reprofileLevel_strictMono (x : ℝ) {g t : ℝ} (hg : 0 < g) (ht : 0 < t) :
    StrictMono (reprofileLevel x g t) := by
  intro a b hab
  apply sub_pos.mp
  rw [reprofileLevel_sub x g t hab.le]
  exact mul_pos hg ((pow_pos ht a).trans_le (pow_le_intervalSum ht (Finset.mem_Ico.mpr ⟨le_rfl,hab⟩)))

/-- A comparison of successive positive-height gaps, in the direction needed
    to make all secants after the first two monotone. -/
def FavorableGap (τ : Ori) (r earlier later : ℝ) : Prop :=
  match τ with
  | .plus => later ≤ r*earlier
  | .minus => earlier ≤ r*later

theorem reprofileLevel_shrinking {x g t r : ℝ} {N a b c : ℕ}
    (hg : 0 ≤ g) (ht : 0 < t) (ht₁ : t ≤ 1) (hr : 0 ≤ r)
    (htr : (N : ℝ)*t ≤ r) (hab : a < b) (hbc : b < c) (hN : c ≤ N) :
    FavorableGap .plus r (reprofileLevel x g t b - reprofileLevel x g t a)
      (reprofileLevel x g t c - reprofileLevel x g t b) := by
  rw [FavorableGap, reprofileLevel_sub x g t hab.le, reprofileLevel_sub x g t hbc.le, ← mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hg
  have hl : t^(b-1) ≤ ∑ i ∈ Finset.Ico a b, t^i :=
    pow_le_intervalSum ht (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  have he : t^b = t^(b-1)*t := by
    conv_lhs => rw [show b = b-1+1 by omega, pow_succ]
  calc
    _ ≤ (N : ℝ)*t^b := intervalSum_le (pow_nonneg ht.le _) hN
      (fun i hi => pow_le_pow_of_le_one ht.le ht₁ (Finset.mem_Ico.mp hi).1)
    _ = ((N : ℝ)*t)*t^(b-1) := by rw [he]; ring
    _ ≤ r*t^(b-1) := mul_le_mul_of_nonneg_right htr (pow_nonneg ht.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hl hr

theorem reprofileLevel_growing {x g t r : ℝ} {N a b c : ℕ}
    (hg : 0 ≤ g) (ht : 1 ≤ t) (hr : 0 ≤ r)
    (htr : (N : ℝ) ≤ r*t) (hab : a < b) (hbc : b < c) (hN : c ≤ N) :
    FavorableGap .minus r (reprofileLevel x g t b - reprofileLevel x g t a)
      (reprofileLevel x g t c - reprofileLevel x g t b) := by
  rw [FavorableGap, reprofileLevel_sub x g t hab.le, reprofileLevel_sub x g t hbc.le, ← mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hg
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hl : t^b ≤ ∑ i ∈ Finset.Ico b c, t^i :=
    pow_le_intervalSum ht₀ (Finset.mem_Ico.mpr ⟨le_rfl,hbc⟩)
  have he : t^b = t^(b-1)*t := by
    conv_lhs => rw [show b = b-1+1 by omega, pow_succ]
  calc
    _ ≤ (N : ℝ)*t^(b-1) := intervalSum_le (pow_nonneg ht₀.le _) (hbc.le.trans hN)
      (fun i hi => pow_le_pow_right₀ ht (by have := (Finset.mem_Ico.mp hi).2; omega))
    _ ≤ (r*t)*t^(b-1) := mul_le_mul_of_nonneg_right htr (pow_nonneg ht₀.le _)
    _ = r*t^b := by rw [he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl hr

theorem reprofileLevel_upper {x g t : ℝ} {N b : ℕ} (hg : 0 ≤ g) (ht : 0 < t)
    (ht₁ : t ≤ 1) (hb : 1 ≤ b) (hN : b ≤ N) :
    reprofileLevel x g t b ≤ x+g+g*((N : ℝ)*t) := by
  have later := reprofileLevel_sub x g t hb
  rw [reprofileLevel_one] at later
  have hsum : (∑ i ∈ Finset.Ico 1 b, t^i) ≤ (N : ℝ)*t :=
    intervalSum_le ht.le hN (fun i hi => by
      simpa only [pow_one] using pow_le_pow_of_le_one ht.le ht₁ (Finset.mem_Ico.mp hi).1)
  linarith [mul_le_mul_of_nonneg_left hsum hg]

theorem reprofileLevel_lower {x g t : ℝ} {b : ℕ} (hg : 0 ≤ g) (ht : 0 < t)
    (hb : 1 < b) : x+g+g*t ≤ reprofileLevel x g t b := by
  have later := reprofileLevel_sub x g t hb.le
  rw [reprofileLevel_one] at later
  have hsum : t ≤ ∑ i ∈ Finset.Ico 1 b, t^i := by
    simpa only [pow_one] using pow_le_intervalSum ht (Finset.mem_Ico.mpr ⟨le_rfl,hb⟩)
  linarith [mul_le_mul_of_nonneg_left hsum hg]

end Kodd
