import MSSReportGrid
import MSSGlobal

/-! The assigned signs of Proposition 2. A zero difference permits
either label. A prescribed start constrains the first assigned label. -/
namespace MSS.Variation
open PL
noncomputable section

def compatible (b : Bool) (x y : ℝ) := if b then x ≤ y else y ≤ x

def assigned (x : ℝ) : List ℝ → List Bool → Prop
  | [],[] => True
  | y::s,b::l => compatible b x y ∧ assigned y s l
  | _,_ => False

def starts (b : Bool) : List Bool → Prop
  | [] => True
  | a::_ => b = a

def firstOK (b : Bool) (x : ℝ) : List ℝ → Prop
  | [] => True
  | y::_ => compatible b x y

def orientation (b : Bool) : ℝ := if b then 1 else -1

def FixedSigns (b : Bool) (A : ℝ) (K : ℕ) (s : List ℝ) :=
  ∃ l, assigned A s l ∧ starts b l ∧ count none l ≤ K

def FreeSigns (A : ℝ) (K : ℕ) (s : List ℝ) :=
  ∃ l, assigned A s l ∧ count none l ≤ K

theorem forcedSublist {x : ℝ} {s : List ℝ} {l : List Bool} (p : assigned x s l) :
    (steps x s).Sublist l := by
  induction s generalizing x l with
  | nil => simp [steps]
  | cons y s ih =>
    cases l with
    | nil => exact p.elim
    | cons b l =>
      have a := ih p.2
      have c := p.1
      rcases lt_trichotomy x y with r|r|r
      · have q : b = true := by cases b <;> simp [compatible,r.not_ge] at *
        simp only [steps,edge,if_pos r,List.singleton_append,q]
        exact .cons_cons true a
      · subst y
        simpa [steps,edge] using a.cons b
      have q : b = false := by cases b <;> simp [compatible,r.not_ge] at *
      simp only [steps,edge,if_neg r.not_gt,if_pos r,List.singleton_append,q]
      exact .cons_cons false a

theorem fill (x : ℝ) (s : List ℝ) (p : Option Bool) :
    ∃ l, assigned x s l ∧ count p l ≤ count p (steps x s) := by
  induction s generalizing x p with
  | nil => exact ⟨[],trivial,le_rfl⟩
  | cons y s ih =>
    rcases lt_trichotomy x y with r|r|r
    · obtain ⟨l,a,k⟩ := ih y (some true)
      exact ⟨true::l,⟨r.le,a⟩,by simpa [steps,edge,r,count] using k⟩
    · subst y
      obtain ⟨l,a,k⟩ := ih x p
      have ex : ∃ b, count p (b::l) = count p l := by
        cases p with
        | some b => exact ⟨b,by simp [count,cost]⟩
        | none =>
          cases l with
          | nil => exact ⟨true,rfl⟩
          | cons b l => exact ⟨b,by simp [count,cost]⟩
      obtain ⟨b,u⟩ := ex
      exact ⟨b::l,⟨by simp [compatible],a⟩,by rw [u]; simpa [steps,edge] using k⟩
    obtain ⟨l,a,k⟩ := ih y (some false)
    exact ⟨false::l,⟨r.le,a⟩,by simpa [steps,edge,r,r.not_gt,count] using k⟩

theorem freeSigns_iff (A : ℝ) (K : ℕ) (s : List ℝ) :
    FreeSigns A K s ↔ ν (A::s) ≤ K := by
  constructor
  · rintro ⟨l,h,k⟩
    exact (count_sub (forcedSublist h) none).trans k
  intro k
  obtain ⟨l,h,u⟩ := fill A s none
  exact ⟨l,h,u.trans k⟩

theorem anchored_count (b : Bool) (A : ℝ) (s : List ℝ) :
    anchored (orientation b) A s = count (some b) (steps A s) := by
  have q : edge (A-orientation b) A = [b] := by
    cases b <;> simp [edge,orientation]
  simp only [anchored,ν,signs,steps,q,List.singleton_append,count,cost,zero_add]

theorem fixedSigns_iff (b : Bool) (A : ℝ) (K : ℕ) (s : List ℝ) :
    FixedSigns b A K s ↔ firstOK b A s ∧ anchored (orientation b) A s ≤ K := by
  rw [anchored_count]
  cases s with
  | nil =>
    simp only [firstOK,steps,count,true_and]
    exact ⟨fun _ => Nat.zero_le K,fun k => ⟨[],trivial,trivial,k⟩⟩
  | cons y s =>
    have reduce (c : compatible b A y) :
        count (some b) (steps A (y::s)) = count (some b) (steps y s) := by
      cases b <;> simp [compatible] at c <;> simp only [steps,edge] <;>
        split_ifs <;> first | rfl | linarith | simp [count,cost]
    constructor
    · rintro ⟨(_|⟨d,l⟩),a,u,k⟩
      · exact a.elim
      change b = d at u
      subst d
      rw [reduce a.1]
      exact ⟨a.1,(count_sub (forcedSublist a.2) (some b)).trans (by simpa [count,cost] using k)⟩
    rintro ⟨c,k⟩
    rw [reduce c] at k
    obtain ⟨l,a,v⟩ := fill y s (some b)
    exact ⟨b::l,⟨c,a⟩,rfl,by simpa [count,cost] using v.trans k⟩


theorem initialAverage (b : Bool) (A t y : ℝ) (h : 0 < t) :
    compatible b A (y/t) ↔ 0 ≤ orientation b * (y-A*t) := by
  cases b
  · simp [compatible,orientation,div_le_iff₀ h]
  simp [compatible,orientation,le_div_iff₀ h]

theorem assignedAll (b : Bool) (A : ℝ) (K : ℕ) (L : ℝ → ℝ) :
    onAll (orientation b) A K L ↔
      Loss L ∧ ∀ s, Grid 0 s → FixedSigns b A K (slopes L 0 s) := by
  constructor
  · rintro ⟨l,e,p⟩
    refine ⟨l,fun s g => (fixedSigns_iff _ _ _ _).mpr ⟨?_,p s g⟩⟩
    cases s with
    | nil => trivial
    | cons t s =>
      simp only [slopes,firstOK,secant,l.2.2.1,sub_zero]
      exact (initialAverage b A t _ g.1).mpr (e t g.1.le)
  rintro ⟨l,p⟩
  refine ⟨l,?_,fun s g => ((fixedSigns_iff _ _ _ _).mp (p s g)).2⟩
  intro t ht
  rcases ht.eq_or_lt with rfl|v
  · simp [l.2.2.1]
  have q := ((fixedSigns_iff _ _ _ _).mp (p [t] ⟨v,trivial⟩)).1
  simp only [slopes,firstOK,secant,l.2.2.1,sub_zero] at q
  exact (initialAverage _ _ _ _ v).mp q

theorem freeAll (A : ℝ) (K : ℕ) (L : ℝ → ℝ) :
    onAll 0 A K L ↔ Loss L ∧ ∀ s, Grid 0 s → FreeSigns A K (slopes L 0 s) := by
  have h (s) : anchored 0 A s = ν (A::s) := by simp [anchored,ν,signs,steps,edge]
  simp [onAll,h,freeSigns_iff]

theorem terminal_eq (A d : ℝ) :
    terminal (orientation true) A d = max d A ∧ terminal (orientation false) A d = min d A := by
  unfold terminal orientation
  simp only [if_true,Bool.false_eq_true,if_false,one_mul,neg_one_mul]
  constructor <;> split <;> first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)] |
    rw [min_eq_left (by linarith)] | rw [min_eq_right (by linarith)]

end
end MSS.Variation
#check MSS.Variation.freeSigns_iff
#print axioms MSS.Variation.freeSigns_iff
#check MSS.Variation.fixedSigns_iff
#print axioms MSS.Variation.fixedSigns_iff
#check MSS.Variation.assignedAll
#print axioms MSS.Variation.assignedAll
#check MSS.Variation.terminal_eq
#print axioms MSS.Variation.terminal_eq
