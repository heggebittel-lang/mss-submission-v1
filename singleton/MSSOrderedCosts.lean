import MSSPhysical
import Mathlib.Data.ENat.Lattice

/-! Appendix E.2. Minima take the value infinity when the set of
separating questionnaires is empty. The fixed negative policy has
only a lower bound in the nontrivial dimensions. -/
namespace MSS.Singleton
open Kodd OrderedReport OpenDesign
noncomputable section
variable {n K : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def leastQuestions (s : Set ℕ) : ℕ∞ := sInf ((fun q : ℕ => (q : ℕ∞)) '' s)

theorem least_eq {s : Set ℕ} {q : ℕ} (h : IsLeast s q) : leastQuestions s = q := by
  apply le_antisymm
  · exact sInf_le ⟨q,h.1,rfl⟩
  apply le_sInf
  rintro _ ⟨x,l,rfl⟩
  dsimp only
  exact_mod_cast h.2 l

theorem least_top : leastQuestions ∅ = ⊤ := by simp [leastQuestions]

def M (n : ℕ) (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (K : ℕ) (τ : Ori) :=
  leastQuestions {q | ∃ D : Dataset n F, D.queryCount = q ∧
    D.FixedFits τ (K+1) ∧ ¬ D.FixedFits τ K}

def E (n : ℕ) (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (K : ℕ) :=
  leastQuestions (costs n F true K)

/-- Here ι indexes trades, before forming the knots. -/
theorem rawPointwise {ι : Type*} [Fintype ι] (S : Support n ι) (a : ι → F)
    (h : ∀ i, 0 < a i) (K : ℕ) :
    let D := S.normalize a h
    (∀ τ, D.FixedFits τ (K+1) → ¬ D.FixedFits τ K →
      K+3 ≤ n ∧ K+2+(K+3)/2 ≤ Fintype.card ι) ∧
    (Fintype.card ι ≤ K+2+(K+3)/2 → D.CommonFits (K+1) → D.CommonFits K) ∧
    (Fintype.card ι ≤ 3 → D.CommonFits 0) := by
  intro D
  have c : D.queryCount = Fintype.card ι := S.queryCount a h
  rw [← c]
  refine ⟨?_,path_common_lower D K,ThreeEdges.unconditional D⟩
  intro τ p q
  refine ⟨?_,fixed_lower D τ K p q⟩
  by_contra! b
  exact q (no_fixed_separator_low_dimension K (by omega) D τ p)

theorem lowDimension (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (hn : n ≤ K+2) : (∀ τ, M n F K τ = ⊤) ∧ E n F K = ⊤ ∧
    (∀ c, leastQuestions (openCosts n K c) = ⊤) := by
  refine ⟨?_,?_,fun c => by rw [(physicalEmpty c hn).2,least_top]⟩
  · intro τ
    have e : {q | ∃ D : Dataset n F, D.queryCount = q ∧
        D.FixedFits τ (K+1) ∧ ¬ D.FixedFits τ K} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨D,_,p,q⟩
      exact q (no_fixed_separator_low_dimension K hn D τ p)
    rw [M,e,least_top]
  rw [E,emptyCosts true hn,least_top]

theorem fixedNegative (n K : ℕ) (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ((K+2+(K+3)/2 : ℕ) : ℕ∞) ≤ M n F K .minus := by
  apply le_sInf
  rintro _ ⟨q,⟨D,rfl,x,y⟩,rfl⟩
  dsimp only
  exact_mod_cast (show K+2+(K+3)/2 ≤ D.queryCount from fixed_lower D .minus K x y)

theorem realBudgets (hn : K+3 ≤ n) :
    let b := K+2+(K+3)/2
    M n ℝ K .plus = b ∧ (b : ℕ∞) ≤ M n ℝ K .minus ∧ E n ℝ K = (↑(b+1 : ℕ) : ℕ∞) ∧
    leastQuestions (openCosts n K false) = b ∧
    leastQuestions (openCosts n K true) = (↑(b+1 : ℕ) : ℕ∞) :=
  ⟨least_eq (realMinimum false hn),fixedNegative n K ℝ,least_eq (pathRealMinimum hn),
    least_eq (physicalMinimum false hn).2,least_eq (physicalMinimum true hn).2⟩

theorem subfieldBudgets (B : Subfield ℝ) (hn : K+3 ≤ n) :
    let b := K+2+(K+3)/2
    M n B K .plus = b ∧ (b : ℕ∞) ≤ M n B K .minus ∧ E n B K = (↑(b+1 : ℕ) : ℕ∞) :=
  ⟨least_eq (subfieldMinimum B false hn),fixedNegative n K B,least_eq (pathSubfieldMinimum B hn)⟩

end
end MSS.Singleton
#check MSS.Singleton.rawPointwise
#print axioms MSS.Singleton.rawPointwise
#check MSS.Singleton.lowDimension
#print axioms MSS.Singleton.lowDimension
#check MSS.Singleton.fixedNegative
#print axioms MSS.Singleton.fixedNegative
#check MSS.Singleton.realBudgets
#print axioms MSS.Singleton.realBudgets
#check MSS.Singleton.subfieldBudgets
#print axioms MSS.Singleton.subfieldBudgets
