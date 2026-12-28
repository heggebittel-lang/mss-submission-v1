import MSSBox
namespace MSS
variable {ι : Type} [DecidableEq ι] {A B C : ι} {γ : ℝ}

-- Payment A sees B,C,BC. Payment B sees A,C,AC. Payment C sees A,B.
def Ordered8 (W : Finset ι → ℝ) (A B C : ι) :=
  W {A} < W {B} ∧ W {B} < W {C} ∧ W {C} < W {B,C} ∧ W {C} < W {A,C}

def Mono3 (x y z : ℝ) := (x ≤ y ∧ y ≤ z) ∨ (z ≤ y ∧ y ≤ x)

def BothRows (W : Finset ι → ℝ) (A B C : ι) (γ : ℝ) :=
  Mono3 (W {B}) ((W {C}-W {B})/(1/γ)) (W {B,C}-W {C}) ∧
  Mono3 (W {A}) ((W {C}-W {A})/(1/2)) (W {A,C}-W {C})

theorem eight (t : Trio A B C) (hg : 0 < γ) (hu : γ ≤ 1) :
    (∃ W, Gain γ W ∧ Ordered8 W A B C) ∧
    ¬ ∃ W, Gain γ W ∧ Ordered8 W A B C ∧ BothRows W A B C γ := by
  constructor
  · let x := fun i : ι => if i = A then (1 : ℝ) else if i = B then 2 else 4
    let W := fun S : Finset ι => ∑ i ∈ S, x i
    have a : Gain 1 W := (additive_iff W).mpr ⟨x,by
      intro i
      unfold x
      split
      · linarith
      split <;> linarith,fun _ => rfl⟩
    refine ⟨W,⟨a.zero,a.pos,a.sub,?_⟩,?_⟩
    · intro i S hn
      have hi : 0 < W {i} := by simpa [Marg,a.zero] using a.pos i ∅ (by simp)
      exact (mul_le_mul_of_nonneg_right hu hi.le).trans (a.floor i S hn)
    · simp [Ordered8,W,x,t.ab.symm,t.ac.symm,t.bc.symm,t.bc,t.ac]
      repeat' first | constructor | linarith
  · rintro ⟨W,h,o,r,s⟩
    have hb : 0 < W {B} := by simpa [Marg,h.zero] using h.pos B ∅ (by simp)
    have l := h.floor B {C} (by simp [t.bc])
    have u := h.sub A ∅ {C} (by simp) (by simp [t.ac])
    simp [Marg,h.zero] at l u
    have lb : γ*W {B} ≤ (W {C}-W {B})/(1/γ) := by
      rcases r with r|r
      · exact (show γ*W {B} ≤ W {B} by nlinarith).trans r.1
      · exact l.trans r.1
    have ub : (W {C}-W {A})/(1/2) ≤ W {A} := by
      rcases s with s|s
      · exact s.2.trans (by linarith)
      · exact s.2
    rw [one_div,div_inv_eq_mul] at lb
    have e : W {B} ≤ W {C}-W {B} := le_of_mul_le_mul_right
      (by rw [mul_comm (W {B})]; exact lb) hg
    have f := (div_le_iff₀ (show (0 : ℝ) < 1/2 by linarith)).mp ub
    exact eight_conflict (z := W {C}) hb o.1 (by linarith) (by linarith)
end MSS


