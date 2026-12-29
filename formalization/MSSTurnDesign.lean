import MSSRepeatedMenu
namespace MSS.Variation.Repeated
noncomputable section

def alt : ℕ → Bool → List GapWidth
  | 0, _ => []
  | n+1, b => (1,if b then 1 else 2) :: alt n (!b)

theorem shape (n : ℕ) (b : Bool) : Positive (alt n b) ∧ (alt n b).length = n := by
  induction n generalizing b with
  | zero => simp [alt,Positive]
  | succ n ih =>
    obtain ⟨p,e⟩ := ih (!b)
    refine ⟨?_,by simp [alt,e]⟩
    intro x h
    rcases List.mem_cons.mp h with rfl|h
    · cases b <;> norm_num
    exact p x h

def seqSigns : ℕ → Bool → List Bool
  | 0, _ => []
  | n+1, b => b :: seqSigns n (!b)

theorem seqSteps (n : ℕ) (b : Bool) :
    steps (if b then 1/2 else 1) ((alt n b).map (fun p => 1/p.2)) = seqSigns n b := by
  induction n generalizing b with
  | zero => simp [alt,steps,seqSigns]
  | succ n ih =>
    have e := ih (!b)
    cases b <;> norm_num [alt,steps,seqSigns,edge] at e ⊢ <;> exact e

theorem seqCount (n : ℕ) (b : Bool) :
    count (some (!b)) (seqSigns n b) = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    have e := ih (!b)
    simp only [Bool.not_not] at e
    cases b <;> simp [seqSigns,count,cost] at e ⊢ <;> omega

theorem forceTurns (K n : ℕ) (hn : K+4 ≤ n) :
    ∃ s : List GapWidth, Positive s ∧ (knots 1 s).length + 1 = 2*K+5 ∧
      s.length + 2 ≤ n ∧ IsLeast (MenuBudgets 1 s) (K+1) := by
  have len (s : List GapWidth) (b : ℝ) : (knots b s).length = 2*s.length := by
    induction s generalizing b with
    | nil => rfl
    | cons a s ih =>
      rcases a with ⟨g,d⟩
      simp only [knots,List.length_cons,ih]
      omega
  obtain ⟨p,e⟩ := shape (K+2) false
  refine ⟨_,p,by rw [len,e]; omega,by omega,?_⟩
  have h := menuMinimum 1 zero_lt_one _ p
  have q := seqSteps (K+2) false
  change steps 1 _ = _ at q
  simp only [ν,signs,div_one,q] at h
  rw [seqSigns,count] at h
  have r : count (some false) (seqSigns (K+1) (!false)) = K+1 := seqCount (K+1) true
  rw [r] at h
  simpa [cost] using h
end
end MSS.Variation.Repeated
#check MSS.Variation.Repeated.forceTurns
#print axioms MSS.Variation.Repeated.forceTurns
