import MSSGap

namespace MSS.Cycles
variable {V : Type} {R : V → V → ℝ → Prop}

inductive Walk (R : V → V → ℝ → Prop) : V → V → ℝ → Prop
  | nil (x) : Walk R x x 1
  | forward {x y z p r} : Walk R x y p → R y z r → Walk R x z (p*r)
  | backward {x y z p r} : Walk R x y p → R z y r → Walk R x z (p/r)

theorem append {x y z : V} {p q} (a : Walk R x y p) (b : Walk R y z q) :
    Walk R x z (p*q) := by
  induction b with
  | nil => simpa
  | forward _ e ih => rw [← mul_assoc]; exact .forward ih e
  | backward _ e ih => rw [← mul_div_assoc]; exact .backward ih e

theorem back {x y : V} {p} (a : Walk R x y p) : ∃ q, Walk R y x q := by
  induction a with
  | nil => exact ⟨_,.nil _⟩
  | forward _ e ih =>
    obtain ⟨q,h⟩ := ih
    exact ⟨_,append (.backward (.nil _) e) h⟩
  | backward _ e ih =>
    obtain ⟨q,h⟩ := ih
    exact ⟨_,append (.forward (.nil _) e) h⟩

def origins (R : V → V → ℝ → Prop) (v : V) : Set V := {u | ∃ p, Walk R u v p}

theorem criterion (pos : ∀ x y r, R x y r → 0 < r) :
    (∃ f : V → ℝ, (∀ v, 0 < f v) ∧ ∀ x y r, R x y r → f y = f x * r) ↔
      ∀ x p, Walk R x x p → p = 1 := by
  constructor
  · rintro ⟨f,p,h⟩
    have tel {x y w} (a : Walk R x y w) : f y = f x * w := by
      induction a with
      | nil => simp
      | forward _ e ih => rw [h _ _ _ e,ih,mul_assoc]
      | backward _ e ih =>
        rw [← mul_div_assoc,eq_div_iff (pos _ _ _ e).ne',← h _ _ _ e,ih]
    intro x w a
    exact mul_left_cancel₀ (p x).ne' (by rw [mul_one]; exact (tel a).symm)
  · intro c
    have hp {x y w} (a : Walk R x y w) : 0 < w := by
      induction a with
      | nil => exact zero_lt_one
      | forward _ e ih => exact mul_pos ih (pos _ _ _ e)
      | backward _ e ih => exact div_pos ih (pos _ _ _ e)
    let root (s : {s : Set V // s.Nonempty}) := Classical.choose s.property
    let comp (v : V) : {s : Set V // s.Nonempty} := ⟨origins R v, v, _, .nil v⟩
    have get (v : V) : ∃ w, Walk R (root (comp v)) v w :=
      Classical.choose_spec (comp v).property
    choose f hf using get
    refine ⟨f,fun v => hp (hf v),?_⟩
    intro x y r e
    have eq : comp x = comp y := by
      apply Subtype.ext
      ext u
      change (∃ w, Walk R u x w) ↔ ∃ w, Walk R u y w
      exact ⟨by rintro ⟨w,a⟩; exact ⟨_,.forward a e⟩,
        by rintro ⟨w,a⟩; exact ⟨_,.backward a e⟩⟩
    have a := Walk.forward (hf x) e
    rw [eq] at a
    obtain ⟨q,b⟩ := back (hf y)
    exact mul_right_cancel₀ (hp b).ne' ((c _ _ (append (hf y) b)).trans
      (c _ _ (append a b)).symm)

open Kodd
def row (x y : ℝ) (k : ℕ) := ∃ τ, reversalAtMost τ k [x,y]
def six (k : ℕ) := ∃ A B C : ℝ, 0 < B ∧ B < A ∧ A < C ∧
  row (B-A) (C-2*B) k ∧ row (A-B) (C-2*A) k ∧ row (B-C) (A-2*B) k

theorem constant {x y : ℝ} (h : row x y 0) :
    (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0) := by
  obtain ⟨_,s,m,_,l⟩ := h
  cases m with
  | cons a t =>
    cases t with
    | cons b u =>
      cases u
      rename_i i j
      cases i <;> cases j <;> simp_all [switchCount,switchCount.go,compatibleEntry]

theorem sixAttainment : IsLeast {k | six k} 1 := by
  constructor
  · refine ⟨2,1,3,by norm_num,by norm_num,by norm_num,
      ⟨.minus,[.minus,.plus],?_,rfl,?_⟩,
      ⟨.plus,[.plus,.minus],?_,rfl,?_⟩,
      ⟨.minus,[.minus,.minus],?_,rfl,?_⟩⟩
    all_goals norm_num [compatibleCompletion,compatibleEntry,switchCount,switchCount.go] <;> decide
  · rintro k ⟨A,B,C,_,h,_,a,b,_⟩
    by_contra! l
    have : k = 0 := by omega
    subst k
    rcases constant a with h1|h1 <;> rcases constant b with h2|h2 <;> linarith
end MSS.Cycles

#check MSS.Cycles.criterion
#print axioms MSS.Cycles.criterion
#check MSS.Cycles.sixAttainment
#print axioms MSS.Cycles.sixAttainment
