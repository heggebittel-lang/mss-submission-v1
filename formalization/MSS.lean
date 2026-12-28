import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace MSS

-- g2 is normalized to q. Only the A,C pair has a discount r-y.
-- A=r, B=q, C=q+p+r-y. Smallest A and C marginals are y and q+p.
def Pair (γ q p r y : ℝ) : Prop :=
  0 < r ∧ 0 < y ∧ y ≤ r ∧ y < q ∧ γ*r ≤ y ∧ γ*(q+p+r-y) ≤ q+p

variable {a q p v γ : ℝ}

theorem pair_test (ha : 0 < a) (hq : 0 < q) (hp : 0 < p) (hv : 0 < v)
    (hg : 0 ≤ γ) (hu : γ ≤ 1) :
    ((∃ r y, Pair γ q p r y ∧ r ≤ a ∧ v ≤ q-y) ↔ v < q) ∧
    ((∃ r y, Pair γ q p r y ∧ a ≤ r ∧ q-y ≤ v) ↔ γ*a < q) := by
  constructor
  · constructor
    · rintro ⟨r,y,⟨_,hy,_,_,_,_⟩,_,h⟩
      linarith
    · intro h
      let r := min a ((q-v)/2)
      have hr : 0 < r := lt_min ha (by linarith)
      have hl : r ≤ (q-v)/2 := min_le_right _ _
      refine ⟨r,r,⟨hr,hr,le_rfl,by linarith,?_,?_⟩,min_le_left _ _,by linarith⟩
      · nlinarith
      · nlinarith
  · constructor
    · rintro ⟨r,y,⟨_,_,_,hy,hm,_⟩,hr,_⟩
      exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left hr hg).trans hm) hy
    · intro h
      obtain ⟨y,hy,hyq⟩ := exists_between (max_lt h (show q-v < q by linarith))
      obtain ⟨h1,h2⟩ := max_lt_iff.mp hy
      have pos := lt_of_le_of_lt (mul_nonneg hg ha.le) h1
      let r := max a y
      have hr : a ≤ r := le_max_left _ _
      have hm : γ*r ≤ y := by
        unfold r
        rcases max_choice a y with e|e
        · rw [e]
          exact h1.le
        · rw [e]
          nlinarith
      refine ⟨r,y,⟨ha.trans_le hr,pos,le_max_right _ _,hyq,hm,?_⟩,hr,by linarith⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ q+p-y by linarith)]

-- Any admissible W, before normalization, has g2 > g4 and g2 ≥ g4+γ*g1.
theorem necessary {x b d : ℝ} (ha : 0 < a) (hx : 0 < x) (hd : 0 < d)
    (h : d < b) (hm : d + γ*x ≤ b) (hq : 0 < q) :
    (b*v ≤ d*q → v < q) ∧ (b*a ≤ x*q → γ*a < q) := by
  constructor
  · intro e
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_left hn (hd.trans h).le]
  · intro e
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_left hn hx.le, mul_le_mul_of_nonneg_right hm ha.le]

theorem tolerance (hg : 0 ≤ γ) {ε : ℝ} (he : 0 ≤ ε) :
    (1+2*ε ≤ γ*(2-ε) ∧ 1+2*ε ≤ 2-2*ε) ↔
    1/2 ≤ γ ∧ ε ≤ min ((2*γ-1)/(2+γ)) (1/4) := by
  rw [le_min_iff, le_div_iff₀ (show 0 < 2+γ by linarith)]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨by nlinarith, by nlinarith, by linarith⟩
  · rintro ⟨_,h,k⟩
    exact ⟨by nlinarith, by linarith⟩

theorem gap_inverse (q n d : ℕ) (hd : 0 < d) :
    (d ≤ min (n-3) ((2*q+1)/3-3) ↔
      d+3 ≤ n ∧ d+2+(d+3)/2+1 ≤ q) ∧
    (d ≤ min (n-3) (2*q/3-2) ↔
      d+3 ≤ n ∧ d+2+(d+3)/2 ≤ q) := by omega

theorem corner {A B C D : ℝ} (hg : 0 ≤ γ) :
    (∀ a b c d : ℝ, A ≤ a → b ≤ B → c ≤ C → D ≤ d →
      b-a ≤ γ*a ∧ b-a ≤ d-c) ↔ B-A ≤ γ*A ∧ B-A ≤ D-C := by
  constructor
  · intro h
    exact h A B C D le_rfl le_rfl le_rfl le_rfl
  · rintro ⟨h,k⟩ a b c d ha hb hc hd
    exact ⟨by linarith [mul_le_mul_of_nonneg_left ha hg], by linarith⟩

theorem eight_conflict {x y z : ℝ} (hy : 0 < y) (h : x < y)
    (row₁ : 2*y ≤ z) (row₂ : z ≤ 3*x/2) : False := by linarith

#check pair_test
#check necessary
#check tolerance
#check gap_inverse
#check corner
#check eight_conflict
#print axioms corner
#print axioms eight_conflict
#print axioms pair_test
#print axioms necessary
#print axioms tolerance
#print axioms gap_inverse
end MSS


