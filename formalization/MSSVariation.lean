import MSS
namespace MSS.Variation

def cost (a : Option Bool) (b : Bool) : ℕ :=
  match a with
  | none => 0
  | some d => if d = b then 0 else 1

def count (a : Option Bool) : List Bool → ℕ
  | [] => 0
  | b::s => cost a b + count (some b) s

theorem jump (a : Option Bool) (b : Bool) (s : List Bool) :
    count a s ≤ cost a b + count (some b) s := by
  cases s with
  | nil => simp [count]
  | cons c s =>
    simp only [count]
    have h : cost a c ≤ cost a b + cost (some b) c := by
      cases a with
      | none => simp [cost]
      | some d =>
        by_cases e : d = b
        · subst d; simp [cost]
        simp [cost,e]; split <;> split <;> omega
    omega

theorem count_sub {s t : List Bool} (h : s.Sublist t) (a : Option Bool) :
    count a s ≤ count a t := by
  induction h generalizing a with
  | slnil => exact le_rfl
  | cons b h ih => exact (ih a).trans (jump a b _)
  | cons_cons b h ih => exact Nat.add_le_add_left (ih (some b)) _

noncomputable def edge (x y : ℝ) : List Bool :=
  if x < y then [true] else if y < x then [false] else []

noncomputable def steps (x : ℝ) : List ℝ → List Bool
  | [] => []
  | y::l => edge x y ++ steps y l

noncomputable def signs : List ℝ → List Bool
  | [] => []
  | x::l => steps x l

noncomputable def ν (l : List ℝ) := count none (signs l)

theorem triangle (x y z : ℝ) : (edge x z).Sublist (edge x y ++ edge y z) := by
  by_cases u : x < z
  · rw [edge,if_pos u,List.singleton_sublist,List.mem_append]
    by_cases v : x < y
    · exact Or.inl (by simp [edge,v])
    exact Or.inr (by simp [edge,show y < z by linarith])
  by_cases v : z < x
  · rw [edge,if_neg u,if_pos v,List.singleton_sublist,List.mem_append]
    by_cases w : y < x
    · exact Or.inl (by simp [edge,w,w.not_gt])
    have l : z < y := by linarith
    exact Or.inr (by simp [edge,l,l.not_gt])
  simp [edge,u,v]

theorem erase (p : List ℝ) (y : ℝ) (l : List ℝ) :
    (signs (p ++ l)).Sublist (signs (p ++ y::l)) := by
  induction p with
  | nil =>
    cases l with
    | nil => simp [signs]
    | cons z t => simp only [List.nil_append,signs,steps]; exact List.sublist_append_right _ _
  | cons x p ih =>
    cases p with
    | nil =>
      cases l with
      | nil => simp [signs,steps]
      | cons z t =>
        simp only [List.cons_append,List.nil_append,signs,steps,← List.append_assoc]
        exact (triangle x y z).append_right _
    | cons z t =>
      simp only [List.cons_append,signs,steps] at ih ⊢
      exact ih.append_left _

private theorem prependEq {s t : List Bool} (h : ∀ a, count a s = count a t)
    (p : List Bool) : ∀ a, count a (p++s) = count a (p++t) := by
  induction p with
  | nil => exact h
  | cons b p ih => intro a; simp [count,ih]

def Between (x m y : ℝ) := (x ≤ m ∧ m ≤ y) ∨ (y ≤ m ∧ m ≤ x)

theorem splitEdge {x m y : ℝ} (h : Between x m y) (l : List Bool) (a : Option Bool) :
    count a (edge x m ++ (edge m y ++ l)) = count a (edge x y ++ l) := by
  by_cases e : x = m
  · subst m; simp [edge]
  by_cases f : m = y
  · subst m; simp [edge]
  rcases h with ⟨i,j⟩|⟨i,j⟩
  · simp [edge,i.lt_of_ne e,j.lt_of_ne f,(i.lt_of_ne e).trans_le j,count,cost]
  have u := i.lt_of_ne (Ne.symm f)
  have v := j.lt_of_ne (Ne.symm e)
  have w := u.trans v
  simp [edge,u,v,w,u.not_gt,v.not_gt,w.not_gt,count,cost]

theorem refineEdge {x m y : ℝ} (h : Between x m y) (p l : List ℝ) (a : Option Bool) :
    count a (signs (p ++ x::m::y::l)) = count a (signs (p ++ x::y::l)) := by
  induction p generalizing a with
  | nil => exact splitEdge h (steps y l) a
  | cons z p ih =>
    cases p with
    | nil => exact prependEq ih (edge z x) a
    | cons w p => exact prependEq ih (edge z w) a

theorem merge {x m y : ℝ} (h : Between x m y) (p l : List ℝ) :
    ν (p ++ m::l) ≤ ν (p ++ x::y::l) := by
  have i := count_sub (erase p x (m::l)) none
  have j := count_sub (erase (p++[x,m]) y l) none
  simp only [List.append_assoc,List.cons_append,List.nil_append] at j
  unfold ν
  rw [← refineEdge h p l none]
  exact i.trans j
end MSS.Variation
