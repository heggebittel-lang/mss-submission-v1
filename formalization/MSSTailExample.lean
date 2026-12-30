import MSSSignGrid

namespace MSS.Variation
open PL
noncomputable section

/-- When the observed secants are supplied explicitly, there is no choice
of a different last secant that can relax the terminal condition. -/
theorem lastSecant {b : Bool} {A d : ℝ} {l : List (ℝ × ℝ)} {p : List ℝ}
    (a : 0 < A) (h : Times 0 l) (eq : differences 0 0 l = p ++ [d]) (K : ℕ) :
    (∃ L, Loss L ∧ PL.Fits L l ∧ ∀ s, Grid 0 s → FixedSigns b A K (slopes L 0 s)) ↔
      strictPoints 0 0 l ∧ (∀ z ∈ l, 0 ≤ orientation b*(z.2-A*z.1)) ∧
      0 < d ∧ FixedSigns b A K (p ++ [d,terminal (orientation b) A d]) := by
  have t := (rowGrid (orientation b) A K l a h).symm.trans (checked_iff b A K l a)
  simp only [assignedAll] at t
  rw [← show (∃ L, (Loss L ∧ ∀ s, Grid 0 s → FixedSigns b A K (slopes L 0 s)) ∧
    PL.Fits L l) ↔ (∃ L, Loss L ∧ PL.Fits L l ∧ ∀ s, Grid 0 s →
      FixedSigns b A K (slopes L 0 s)) from exists_congr fun _ => by tauto, t]
  unfold FiniteAssigned
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,fun ⟨v,z⟩ => .inr ⟨p,d,v,eq,z⟩⟩
  rintro (rfl|⟨q,c,v,u,z⟩)
  · simp [differences] at eq
  have e := congrArg List.reverse (eq.symm.trans u)
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,
    List.cons.injEq,List.reverse_inj] at e
  obtain ⟨rfl,rfl⟩ := e
  exact ⟨v,z⟩

def twoHeights : List (ℝ × ℝ) := [(1,2),(2,5/2)]

theorem oneObserved (K : ℕ) :
    FixedSigns true 1 K (differences 0 0 twoHeights) ↔ 1 ≤ K := by
  norm_num [twoHeights,differences,fixedSigns_iff,firstOK,compatible,anchored_count,
    steps,edge,count,cost]

theorem twoOnHalfLine (K : ℕ) :
    (∃ L, Loss L ∧ PL.Fits L twoHeights ∧
      ∀ s, Grid 0 s → FixedSigns true 1 K (slopes L 0 s)) ↔ 2 ≤ K := by
  rw [lastSecant zero_lt_one (by norm_num [twoHeights,Times]) (p := [2]) (d := 1/2)
    (by norm_num [twoHeights,differences])]
  norm_num [twoHeights,strictPoints,orientation,terminal,fixedSigns_iff,firstOK,
    compatible,anchored,ν,signs,steps,edge,count,cost]

theorem linearTailFails {L : ℝ → ℝ} (h : PL.Fits L twoHeights)
    (last : ∀ t, (2:ℝ) ≤ t → L t = L 2 + (t-2)/2) :
    ∀ t, (3:ℝ) < t → L t < t := by
  have e : L 2 = 5/2 := h (2,5/2) (by simp [twoHeights])
  intro t ht
  rw [last t (by linarith),e]
  linarith

end
end MSS.Variation
#check MSS.Variation.lastSecant
#print axioms MSS.Variation.lastSecant
#check MSS.Variation.oneObserved
#print axioms MSS.Variation.oneObserved
#check MSS.Variation.twoOnHalfLine
#print axioms MSS.Variation.twoOnHalfLine
#check MSS.Variation.linearTailFails
#print axioms MSS.Variation.linearTailFails
