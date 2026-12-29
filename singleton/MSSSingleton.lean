import MSSCycles

namespace MSS.Cycles
variable {J G : Type}

def incidence (P : J → G → ℝ → Prop) : J ⊕ G → J ⊕ G → ℝ → Prop
  | .inl j, .inr i, r => P j i r
  | _, _, _ => False

theorem linearLosses (P : J → G → ℝ → Prop) (pos : ∀ j i r, P j i r → 0 < r) :
    (∃ (s : J → ℝ) (g : G → ℝ), (∀ j, 0 < s j) ∧ (∀ i, 0 < g i) ∧
      ∀ j i r, P j i r → g i = s j * r) ↔
    ∀ x p, Walk (incidence P) x x p → p = 1 := by
  have h : ∀ x y r, incidence P x y r → 0 < r := by
    rintro (j|i) (k|l) r e
    · contradiction
    · exact pos j l r e
    · contradiction
    · contradiction
  rw [← criterion h]
  constructor
  · rintro ⟨s,g,a,b,c⟩
    refine ⟨Sum.elim s g,?_,?_⟩
    · rintro (j|i)
      · exact a j
      · exact b i
    · rintro (j|i) (k|l) r e
      · contradiction
      · exact c j l r e
      · contradiction
      · contradiction
  · rintro ⟨f,a,b⟩
    exact ⟨fun j => f (.inl j),fun i => f (.inr i),fun _ => a _,fun _ => a _,
      fun j i r e => b (.inl j) (.inr i) r e⟩
end MSS.Cycles
#check MSS.Cycles.linearLosses
#print axioms MSS.Cycles.linearLosses

#check Kodd.OpenDesign.no_fixed_separator_low_dimension
#print axioms Kodd.OpenDesign.no_fixed_separator_low_dimension
#check Kodd.complete_saturation
#print axioms Kodd.complete_saturation
#check Kodd.complete_projection_saturation
#print axioms Kodd.complete_projection_saturation
