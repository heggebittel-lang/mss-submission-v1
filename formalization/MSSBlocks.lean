import MSSVariation
import MSSSaturation
namespace MSS.Variation
noncomputable section
-- A pair records a slope and its strictly positive weight.
abbrev Entry := ℝ × ℝ
def mass (s : List Entry) := (s.map Prod.snd).sum
def total (s : List Entry) := (s.map (fun p => p.1*p.2)).sum
def avg (s : List Entry) := total s / mass s
def Valid (s : List Entry) := s ≠ [] ∧ ∀ p ∈ s, 0 < p.2

theorem mass_pos {s : List Entry} (h : Valid s) : 0 < mass s := by
  induction s with
  | nil => exact (h.1 rfl).elim
  | cons p s ih =>
    have a := h.2 p (by simp)
    by_cases e : s = []
    · subst s; simpa [mass] using a
    exact add_pos a (ih ⟨e,fun q k => h.2 q (by simp [k])⟩)

theorem avg_between {p : Entry} {s : List Entry} (h : Valid s) (hp : 0 < p.2) :
    Between p.1 (avg (p::s)) (avg s) := by
  have k := mass_pos h
  have e : avg s * mass s = total s := div_mul_cancel₀ _ k.ne'
  have m : avg (p::s) = (p.1*p.2+total s)/(p.2+mass s) := by
    simp [avg,total,mass]
  rw [m]
  have d := add_pos hp k
  rcases le_total p.1 (avg s) with l|l
  · left
    rw [le_div_iff₀ d,div_le_iff₀ d]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right l k.le,mul_le_mul_of_nonneg_right l hp.le]
  right
  rw [le_div_iff₀ d,div_le_iff₀ d]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right l k.le,mul_le_mul_of_nonneg_right l hp.le]

theorem compress {s : List Entry} (h : Valid s) (p l : List ℝ) :
    ν (p ++ avg s :: l) ≤ ν (p ++ (s.map Prod.fst ++ l)) := by
  induction s generalizing p with
  | nil => exact (h.1 rfl).elim
  | cons x s ih =>
    have a := h.2 x (by simp)
    by_cases e : s = []
    · subst s
      simp [avg,total,mass,mul_div_cancel_right₀ _ a.ne']
    have v : Valid s := ⟨e,fun y k => h.2 y (by simp [k])⟩
    have j := ih v (p++[x.1])
    simp only [List.append_assoc,List.cons_append,List.nil_append] at j
    exact (merge (avg_between v a) p l).trans j

-- Arbitrary gaps, including unused initial and terminal entries.
inductive Blocks : List ℝ → List ℝ → Prop
  | done : Blocks [] []
  | skip {s b} (x : ℝ) : Blocks s b → Blocks (x::s) b
  | take {s b} (w : List Entry) : Valid w → Blocks s b →
      Blocks (w.map Prod.fst ++ s) (avg w :: b)

theorem blocks_prefix {s b : List ℝ} (h : Blocks s b) (p : List ℝ) :
    ν (p++b) ≤ ν (p++s) := by
  induction h generalizing p with
  | done => exact le_rfl
  | skip x _ ih => exact (ih p).trans (count_sub (erase p x _) none)
  | @take s b w hw _ ih =>
    have k := ih (p++[avg w])
    simp only [List.append_assoc,List.cons_append,List.nil_append] at k
    exact k.trans (compress hw p s)

theorem averages {s b : List ℝ} (h : Blocks s b) : ν b ≤ ν s := blocks_prefix h []
end
end MSS.Variation
#check MSS.Variation.jump
#print axioms MSS.Variation.jump
#check MSS.Variation.count_sub
#print axioms MSS.Variation.count_sub
#check MSS.Variation.triangle
#print axioms MSS.Variation.triangle
#check MSS.Variation.erase
#print axioms MSS.Variation.erase
#check MSS.Variation.splitEdge
#print axioms MSS.Variation.splitEdge
#check MSS.Variation.refineEdge
#print axioms MSS.Variation.refineEdge
#check MSS.Variation.merge
#print axioms MSS.Variation.merge
#check MSS.Variation.mass_pos
#print axioms MSS.Variation.mass_pos
#check MSS.Variation.avg_between
#print axioms MSS.Variation.avg_between
#check MSS.Variation.compress
#print axioms MSS.Variation.compress
#check MSS.Variation.blocks_prefix
#print axioms MSS.Variation.blocks_prefix
#check MSS.Variation.averages
#print axioms MSS.Variation.averages
