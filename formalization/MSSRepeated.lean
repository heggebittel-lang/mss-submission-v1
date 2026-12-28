import MSSReportTurns
namespace MSS.Variation.Repeated
open PL
noncomputable section
abbrev GapWidth := ℝ × ℝ
def Positive (s : List GapWidth) := ∀ p ∈ s, 0 < p.1 ∧ 0 < p.2

def knots (b : ℝ) : List GapWidth → List ℝ
  | [] => []
  | (g,d)::s => (b+g)::(b+g+d)::knots (b+g+d) s

def increments (L : ℝ → ℝ) (A b : ℝ) : List GapWidth → Prop
  | [] => True
  | (g,d)::s => L (b+g+d) - L (b+g) = A ∧ increments L A (b+g+d) s

def values (A b y last : ℝ) : List GapWidth → List (ℝ × ℝ)
  | [] => []
  | (g,d)::s =>
    (b+g,y+last*g)::(b+g+d,y+last*g+A)::values A (b+g+d) (y+last*g+A) (A/d) s

theorem knots_grid (s : List GapWidth) (h : Positive s) (b : ℝ) : Grid b (knots b s) := by
  induction s generalizing b with
  | nil => trivial
  | cons p s ih =>
    obtain ⟨g,d⟩ := p
    obtain ⟨hg,hd⟩ := h (g,d) (by simp)
    exact ⟨by linarith,by linarith,ih (fun p e => h p (by simp [e])) _⟩

theorem select (L : ℝ → ℝ) (A b : ℝ) (s : List GapWidth) (h : Positive s)
    (e : increments L A b s) :
    Blocks (slopes L b (knots b s)) (s.map (fun p => A/p.2)) := by
  induction s generalizing b with
  | nil => exact .done
  | cons p s ih =>
    obtain ⟨g,d⟩ := p
    obtain ⟨_,hd⟩ := h (g,d) (by simp)
    have q : increments L A (b+g+d) s := e.2
    have f : secant L (b+g) (b+g+d) = A/d := by
      unfold secant
      rw [show b+g+d-(b+g) = d by ring, e.1]
    have z := ih _ (fun p e => h p (by simp [e])) q
    change Blocks (secant L b (b+g) :: secant L (b+g) (b+g+d) :: _) (A/d :: _)
    rw [f]
    apply Blocks.skip
    have v : Valid [(A/d,(1:ℝ))] := by simp [Valid]
    simpa [avg,mass,total] using Blocks.take [(A/d,(1:ℝ))] v z

theorem scaling (A : ℝ) (h : 0 < A) (s : List ℝ) :
    signs (s.map (fun t => A*t)) = signs s := by
  have e (x y : ℝ) : edge (A*x) (A*y) = edge x y := by
    simp only [edge, mul_lt_mul_iff_right₀ h]


  have aux (x : ℝ) (t : List ℝ) : steps (A*x) (t.map (fun u => A*u)) = steps x t := by
    induction t generalizing x with
    | nil => rfl
    | cons y t ih => simp [steps,e,ih]
  cases s with
  | nil => rfl
  | cons x s => exact aux x s

theorem lower (L : ℝ → ℝ) (A b : ℝ) (s : List GapWidth) (h : Positive s)
    (ha : 0 < A) (hb : 0 < b) (e : increments L A b s) (f : L b-L 0 = A) :
    ∃ t, Grid 0 t ∧ ν (1/b :: s.map (fun p => 1/p.2)) ≤ ν (slopes L 0 t) := by
  have d : secant L 0 b = A/b := by simp [secant,f]
  have z := select L A b s h e
  have v : Valid [(A/b,(1:ℝ))] := by simp [Valid]
  have g : Blocks (slopes L 0 (b::knots b s)) (A/b::s.map (fun p => A/p.2)) := by
    rw [slopes,d]
    simpa [avg,mass,total] using Blocks.take [(A/b,(1:ℝ))] v z
  refine ⟨b::knots b s,⟨hb,knots_grid s h b⟩,?_⟩
  have k := averages g
  have p : ν ((1/b :: s.map (fun p => 1/p.2)).map (fun t => A*t)) =
      ν (1/b :: s.map (fun p => 1/p.2)) := congrArg (count none) (scaling A ha _)
  have eq : (1/b :: s.map (fun p => 1/p.2)).map (fun t => A*t) =
      A/b :: s.map (fun p => A/p.2) := by simp [List.map_map,Function.comp_def,div_eq_mul_inv ]
  rw [eq] at p
  exact p.symm.trans_le k

end
end MSS.Variation.Repeated
#check MSS.Variation.Repeated.lower
#print axioms MSS.Variation.Repeated.lower



