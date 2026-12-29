import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.CongrExclamation

/-!
New finite-precision results, checked independently of the old Compensation oleans.
The topological reduction explicitly exposes the model-specific cone-limit bridge.
The concrete examples below use actual globally increasing concave components.
-/

set_option maxHeartbeats 800000

open Set
open scoped Topology Classical

namespace FinitePrecision

def Positive {ι : Type*} (x : ι → ℝ) : Prop := ∀ i, 0 < x i
def Nonnegative {ι : Type*} (x : ι → ℝ) : Prop := ∀ i, 0 ≤ x i

/-- A positive witness may be chosen separately in each convex feasible set. -/
theorem closure_positive_part {ι : Type*} {C : Set (ι → ℝ)}
    (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hnonneg : ∀ x ∈ C, Nonnegative x)
    (hpos : ∃ y ∈ C, Positive y) :
    closure (C ∩ {x | Positive x}) = C := by
  apply Set.Subset.antisymm
  · exact closure_minimal Set.inter_subset_left hclosed
  · intro x hx
    obtain ⟨y, hy, hpy⟩ := hpos
    have hsegment : openSegment ℝ x y ⊆ C ∩ {x | Positive x} := by
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨hconv hx hy ha.le hb.le hab, ?_⟩
      intro i
      change 0 < a * x i + b * y i
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hnonneg x hx i))
        (mul_pos hb (hpy i))
    exact closure_mono hsegment
      (segment_subset_closure_openSegment (left_mem_segment ℝ x y))

def PositivePart {ι : Type*} (C : Set (ι → ℝ)) : Set (ι → ℝ) :=
  C ∩ {x | Positive x}

def LimitSet {X : Type*} (C : ℝ → Set X) : Set X :=
  {x | ∀ e > 0, x ∈ C e}

/-- This is the topological step only. No nominal-cone equality is assumed silently. -/
theorem positive_limit_of_each_radius {ι : Type*} (C : ℝ → Set (ι → ℝ))
    (hclosed : ∀ e > 0, IsClosed (C e))
    (hconv : ∀ e > 0, Convex ℝ (C e))
    (hnonneg : ∀ e > 0, ∀ x ∈ C e, Nonnegative x)
    (hpos : ∀ e > 0, (PositivePart (C e)).Nonempty) :
    LimitSet (fun e => closure (PositivePart (C e))) = LimitSet C := by
  ext x
  simp only [LimitSet, Set.mem_ofPred_eq]
  congr! 2 with e he
  obtain ⟨y, hy, hp⟩ := hpos e he
  rw [PositivePart, closure_positive_part (hclosed e he) (hconv e he)
    (hnonneg e he) ⟨y, hy, hp⟩]

/-- A failure of arbitrary precision is an entire final interval of rejection. -/
theorem eventual_empty_of_not_all_nonempty {X : Type*} (A : ℝ → Set X)
    (hnested : ∀ {e d}, 0 < e → e ≤ d → A e ⊆ A d)
    (hfail : ¬ ∀ e > 0, (A e).Nonempty) :
    ∃ d > 0, ∀ e > 0, e ≤ d → A e = ∅ := by
  push Not at hfail
  obtain ⟨d, hd, hnone⟩ := hfail
  refine ⟨d, hd, ?_⟩
  intro e he hed
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hh := hnested he hed hx
  rw [hnone] at hh
  exact hh

/-- Unconditional set-limit formula at the convex-geometric level. -/
theorem unconditional_positive_limit {ι : Type*} (C : ℝ → Set (ι → ℝ))
    (hclosed : ∀ e > 0, IsClosed (C e))
    (hconv : ∀ e > 0, Convex ℝ (C e))
    (hnonneg : ∀ e > 0, ∀ x ∈ C e, Nonnegative x) :
    LimitSet (fun e => closure (PositivePart (C e))) =
      if ∀ e > 0, (PositivePart (C e)).Nonempty then LimitSet C else ∅ := by
  classical
  split_ifs with hpos
  · exact positive_limit_of_each_radius C hclosed hconv hnonneg hpos
  · push Not at hpos
    obtain ⟨e,he,hempty⟩ := hpos
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hh := hx e he
    change x ∈ closure (PositivePart (C e)) at hh
    rw [hempty,closure_empty] at hh
    exact hh

/-- To replace the intersection by a named nominal cone, its equality is explicit. -/
theorem nominal_cone_limit_bridge {ι : Type*} (C : ℝ → Set (ι → ℝ))
    (R : Set (ι → ℝ))
    (hclosed : ∀ e > 0, IsClosed (C e))
    (hconv : ∀ e > 0, Convex ℝ (C e))
    (hnonneg : ∀ e > 0, ∀ x ∈ C e, Nonnegative x)
    (hmodel : LimitSet C = R) :
    LimitSet (fun e => closure (PositivePart (C e))) =
      if ∀ e > 0, (PositivePart (C e)).Nonempty then R else ∅ := by
  classical
  rw [unconditional_positive_limit C hclosed hconv hnonneg,hmodel]

/-- A boundary point yields unbounded coordinate ratios among positive feasible points. -/
theorem boundary_positive_ratio_unbounded {ι : Type*} {C : Set (ι → ℝ)}
    (hconv : Convex ℝ C) {x y : ι → ℝ} (hx : x ∈ C) (hy : y ∈ C)
    (hnx : Nonnegative x) (hpy : Positive y) {i j : ι}
    (hxi : x i = 0) (hxj : 0 < x j) {M : ℝ} (hM : 0 < M) :
    ∃ z ∈ C, Positive z ∧ M*z i < z j := by
  have hyi := hpy i
  have hyj := hpy j
  have hb : 0 < min (1/2 : ℝ) (x j / (2*M*y i)) :=
    lt_min (by norm_num) (by positivity)
  obtain ⟨t,ht,htb⟩ := exists_between hb
  have ht1 : t < 1/2 := lt_of_lt_of_le htb (min_le_left _ _)
  have htM : t < x j / (2*M*y i) := lt_of_lt_of_le htb (min_le_right _ _)
  have hm := (lt_div_iff₀ (show 0 < 2*M*y i by positivity)).mp htM
  refine ⟨(1-t) • x + t • y, hconv hx hy (by linarith) ht.le (by ring), ?_, ?_⟩
  · intro k
    change 0 < (1-t)*x k + t*y k
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hnx k))
      (mul_pos ht (hpy k))
  · change M*((1-t)*x i+t*y i) < (1-t)*x j+t*y j
    rw [hxi]
    nlinarith [mul_pos (show 0 < (1:ℝ)/2-t by linarith) hxj,
      mul_pos ht hyj]

/-- The important new zero-height case is included: h is only nonnegative. -/
theorem terminal_two_slope_lift {d h q s e : ℝ}
    (hd : 0 < d) (hh : 0 ≤ h) (hq : 0 < q)
    (hs : 0 ≤ s) (hfloor : s * d ≤ h) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ δ < e ∧ δ < d / 2 ∧
      s ≤ h / (d - δ) ∧ h / (d - δ) ≤ q / (2 * δ) := by
  let b := min e (min (d / 2) (q * d / (4 * (h + 1))))
  have hb : 0 < b := lt_min he (lt_min (by positivity) (by positivity))
  obtain ⟨δ, hδ, hδb⟩ := exists_between hb
  have hδe : δ < e := lt_of_lt_of_le hδb (min_le_left _ _)
  have hδd : δ < d / 2 := lt_of_lt_of_le hδb
    ((min_le_right _ _).trans (min_le_left _ _))
  have hδq : δ < q * d / (4 * (h + 1)) := lt_of_lt_of_le hδb
    ((min_le_right _ _).trans (min_le_right _ _))
  have hden : 0 < d - δ := by linarith
  have hqmul : δ * (4 * (h + 1)) < q * d :=
    (lt_div_iff₀ (by positivity)).mp hδq
  refine ⟨δ, hδ, hδe, hδd, ?_, ?_⟩
  · apply (le_div_iff₀ hden).2
    nlinarith [mul_nonneg hs hδ.le]
  · apply (div_le_div_iff₀ hden (by positivity)).2
    nlinarith [mul_pos hq (show 0 < d - 2 * δ by linarith),
      mul_nonneg hh hδ.le]

/-- Cross-multiplied local estimate suffices to force a protected tie in the limit. -/
theorem protected_tie_collapse {v w gap M : ℝ}
    (hg : 0 < gap) (hM : 0 ≤ M)
    (hbound : ∀ e > 0, e < gap / 4 → |v-w| * (gap - 2*e) ≤ 2*e*M) :
    v = w := by
  by_contra hne
  have hab : 0 < |v-w| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let e := min (gap / 8) (|v-w| * gap / (8 * (M + |v-w| + 1)))
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have heg : e ≤ gap / 8 := min_le_left _ _
  have hem : e ≤ |v-w| * gap / (8 * (M + |v-w| + 1)) := min_le_right _ _
  have hm := (le_div_iff₀ (show 0 < 8 * (M + |v-w| + 1) by positivity)).mp hem
  have hh := hbound e he (by linarith)
  nlinarith [mul_pos he hab]

/-- Helpers for actual component witnesses: maxima of positive affine lines. -/
theorem convex_affine (m c : ℝ) : ConvexOn ℝ univ (fun t : ℝ => m*t+c) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  nlinarith [show (a+b)*c = c by rw [hab,one_mul]]

theorem strictMono_affine {m : ℝ} (hm : 0 < m) (c : ℝ) :
    StrictMono (fun t : ℝ => m*t+c) := by
  intro x y hxy
  nlinarith

theorem convex_max {f g : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hg : ConvexOn ℝ univ g) : ConvexOn ℝ univ (fun t => max (f t) (g t)) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have hf' := hf.2 hx hy ha hb hab
  have hg' := hg.2 hx hy ha hb hab
  simp only [smul_eq_mul] at *
  apply max_le
  · exact hf'.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
  · exact hg'.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))

theorem strictMono_max {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictMono g) :
    StrictMono (fun t => max (f t) (g t)) := by
  intro x y hxy
  exact max_lt_max (hf hxy) (hg hxy)

theorem reflected_concave {L : ℝ → ℝ} (hL : ConvexOn ℝ univ L) :
    ConcaveOn ℝ univ (fun x => -L (-x)) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have hh := hL.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
  simp only [smul_eq_mul] at *
  have heq : a * -x + b * -y = -(a*x+b*y) := by ring
  rw [heq] at hh
  linarith

theorem reflected_strictMono {L : ℝ → ℝ} (hL : StrictMono L) :
    StrictMono (fun x => -L (-x)) := by
  intro x y hxy
  exact neg_lt_neg (hL (neg_lt_neg hxy))

end FinitePrecision
