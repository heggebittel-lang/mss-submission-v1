import Kodd.ReversalGeometry
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def chordMean (l r h k : F) : F := (k*l+h*r)/(h+k)

def terminalMean (a b h k : F) : F := b + (k/h)*(b-a)

theorem chordMean_between (l r h k : F) (hlr : l < r) (hh : 0 < h) (hk : 0 < k) :
    l < chordMean l r h k ∧ chordMean l r h k < r := by
  have hsum : 0 < h+k := add_pos hh hk
  have hleft := mul_pos hh (sub_pos.mpr hlr)
  have hright := mul_pos hk (sub_pos.mpr hlr)
  constructor
  · apply (lt_div_iff₀ hsum).mpr
    nlinarith
  · apply (div_lt_iff₀ hsum).mpr
    nlinarith

theorem chordMean_difference (l x r h k : F) (hh : 0 < h) (hk : 0 < k) :
    chordMean l r h k-x = (h*k/(h+k))*((r-x)/k-(x-l)/h) := by
  unfold chordMean
  field_simp [(ne_of_gt hh), (ne_of_gt hk), (ne_of_gt (add_pos hh hk))]
  ring

theorem chordMean_zero_curvature (l r h k : F) (hh : 0 < h) (hk : 0 < k) :
    (r-chordMean l r h k)/k - (chordMean l r h k-l)/h = 0 := by
  have heq := chordMean_difference l (chordMean l r h k) r h k hh hk
  have hfactor : h*k/(h+k) ≠ 0 := ne_of_gt (div_pos (mul_pos hh hk) (add_pos hh hk))
  exact (mul_eq_zero.mp (by simpa using heq.symm)).resolve_left hfactor

theorem terminalMean_above (a b h k : F) (hab : a < b) (hh : 0 < h) (hk : 0 < k) :
    b < terminalMean a b h k := by
  have hp := mul_pos (div_pos hk hh) (sub_pos.mpr hab)
  unfold terminalMean
  linarith

omit [IsStrictOrderedRing F] in
theorem terminalMean_difference (a b x h k : F) (hh : 0 < h) (hk : 0 < k) :
    terminalMean a b h k-x = -k*((x-b)/k-(b-a)/h) := by
  unfold terminalMean
  field_simp [ne_of_gt hh, ne_of_gt hk]
  ring

theorem terminalMean_zero_curvature (a b h k : F) (hh : 0 < h) (hk : 0 < k) :
    (terminalMean a b h k-b)/k - (b-a)/h = 0 := by
  have h := terminalMean_difference a b (terminalMean a b h k) h k hh hk
  exact (mul_eq_zero.mp (by simpa using h.symm)).resolve_left (neg_ne_zero.mpr hk.ne')

/-- This is the exact dynamic recomputation formula; the previous odd gain
    must be read AFTER all preceding modifications. -/
theorem terminalMean_update (a b h k δ : F) :
    terminalMean (a+δ) b h k-terminalMean a b h k = -(k/h)*δ := by
  unfold terminalMean
  ring

omit [Field F] [IsStrictOrderedRing F] in
theorem minus_capacity_step (l x r w A : F)
    (hlx : l < x) (_hxr : x < r) (hlw : l < w) (hwr : w < r)
    (hxw : x ≤ w) (hxA : x ≤ A) :
    ∃ y : F, l < y ∧ y < r ∧ x ≤ y ∧ y ≤ A ∧
      ((y = w ∧ w ≤ A) ∨ (y = A ∧ A < w)) := by
  by_cases h : w ≤ A
  · exact ⟨w, hlw, hwr, hxw, h, Or.inl ⟨rfl, h⟩⟩
  · have hAw : A < w := lt_of_not_ge h
    exact ⟨A, hlx.trans_le hxA, hAw.trans hwr, hxA, le_rfl, Or.inr ⟨rfl, hAw⟩⟩

omit [Field F] [IsStrictOrderedRing F] in
theorem plus_capacity_step (l x r w A : F)
    (_hlx : l < x) (hxr : x < r) (hlw : l < w) (hwr : w < r)
    (hwx : w ≤ x) (hAx : A ≤ x) :
    ∃ y : F, l < y ∧ y < r ∧ y ≤ x ∧ A ≤ y ∧
      ((y = w ∧ A ≤ w) ∨ (y = A ∧ w < A)) := by
  by_cases h : A ≤ w
  · exact ⟨w, hlw, hwr, hwx, h, Or.inl ⟨rfl, h⟩⟩
  · have hwA : w < A := lt_of_not_ge h
    exact ⟨A, hlw.trans hwA, hAx.trans_lt hxr, hAx, le_rfl, Or.inr ⟨rfl, hwA⟩⟩

theorem head_chord_between (b₁ b₂ x₂ : F) (hb₁ : 0 < b₁) (hb : b₁ < b₂) (hx₂ : 0 < x₂) :
    0 < b₁*(x₂/b₂) ∧ b₁*(x₂/b₂) < x₂ := by
  have hb₂ := hb₁.trans hb
  constructor
  · exact mul_pos hb₁ (div_pos hx₂ hb₂)
  · have hfrac : b₁/b₂ < 1 := (div_lt_iff₀ hb₂).mpr (by simpa using hb)
    have hprod := mul_lt_mul_of_pos_right hfrac hx₂
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hprod

theorem head_chord_secants (b₁ b₂ x₂ H : F) (hb₁ : 0 < b₁) (hb : b₁ < b₂) :
    (b₁*(x₂/b₂))/b₁-H = x₂/b₂-H ∧
      (x₂-b₁*(x₂/b₂))/(b₂-b₁) - (b₁*(x₂/b₂))/b₁ = 0 := by
  have hb₂ : 0 < b₂ := hb₁.trans hb
  have hdiff : 0 < b₂-b₁ := sub_pos.mpr hb
  constructor
  · field_simp [hb₁.ne']
  · field_simp [hb₁.ne', hb₂.ne', hdiff.ne']
    ring

end Kodd
