import MSSSignGrid
import MSSPhysical
import MSSFreeOne

/-! The two sign alphabets and the two switch counters agree for every
real slope list. A zero permits both signs, including at the first entry. -/
namespace MSS.Link
open Kodd
noncomputable section

def sign : Ori → Bool
  | .plus => true
  | .minus => false

def dir : Bool → Ori
  | true => .plus
  | false => .minus

@[simp] theorem sign_dir (b) : sign (dir b) = b := by cases b <;> rfl
@[simp] theorem dir_sign (s) : dir (sign s) = s := by cases s <;> rfl

theorem compatible (x y : ℝ) (s : Ori) :
    compatibleEntry (y-x) s ↔ Variation.compatible (sign s) x y := by
  cases s <;> simp [sign,compatibleEntry,Variation.compatible]

theorem labels (x : ℝ) (s : List ℝ) (l : List Ori) :
    compatibleCompletion (differences x s) l ↔ Variation.assigned x s (l.map sign) := by
  induction s generalizing x l with
  | nil => cases l <;> simp [compatibleCompletion,differences,Variation.assigned]
  | cons y s ih =>
    cases l with
    | nil => simp [compatibleCompletion,differences,Variation.assigned]
    | cons b l =>
      simp only [compatibleCompletion,differences,List.forall₂_cons,List.map_cons,
        Variation.assigned,compatible]
      exact and_congr_right fun _ => ih y l

theorem bound (τ : Ori) (l : List Ori) :
    switchCount.go τ l = Variation.count (some (sign τ)) (l.map sign) := by
  induction l generalizing τ with
  | nil => rfl
  | cons b l ih =>
    cases τ <;> cases b <;> simp [switchCount.go,Variation.count,Variation.cost,sign,ih]

theorem switches (l : List Ori) :
    switchCount l = Variation.count none (l.map sign) := by
  cases l with
  | nil => rfl
  | cons b l =>
    simp only [switchCount,List.map_cons,Variation.count,Variation.cost,zero_add,bound]

theorem pinned (τ : Ori) (l : List Ori) :
    startsWith τ l ↔ Variation.starts (sign τ) (l.map sign) := by
  cases l with
  | nil => rfl
  | cons b l =>
    change b = τ ↔ sign τ = sign b
    exact ⟨fun p => congrArg sign p.symm,fun p => by simpa using congrArg dir p.symm⟩

theorem assignments (τ : Ori) (k : ℕ) (x : ℝ) (s : List ℝ) :
    reversalAtMost τ k (differences x s) ↔ Variation.FixedSigns (sign τ) x k s := by
  constructor
  · rintro ⟨l,p,a,b⟩
    exact ⟨l.map sign,(labels _ _ _).mp p,(pinned _ _).mp a,(switches l) ▸ b⟩
  rintro ⟨l,p,a,b⟩
  refine ⟨l.map dir,(labels _ _ _).mpr ?_,(pinned _ _).mpr ?_,?_⟩
  · simpa [List.map_map,Function.comp_def] using p
  · simpa [List.map_map,Function.comp_def] using a
  rw [switches]
  simpa [List.map_map,Function.comp_def] using b

theorem lists (x y : ℝ) (ps : List (ℝ × ℝ)) :
    pointSlopes x y ps = Variation.differences x y ps := by
  induction ps generalizing x y with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp [pointSlopes,Variation.differences,ih]

end
end MSS.Link
#check MSS.Link.compatible
#print axioms MSS.Link.compatible
#check MSS.Link.labels
#print axioms MSS.Link.labels
#check MSS.Link.switches
#print axioms MSS.Link.switches
#check MSS.Link.pinned
#print axioms MSS.Link.pinned
#check MSS.Link.assignments
#print axioms MSS.Link.assignments
#check MSS.Link.lists
#print axioms MSS.Link.lists
