import MSSCone
namespace MSS.BundleCone
open Finset
variable {m : ℕ}

def genSum : List (ℝ × (Fin m → ℝ)) → Fin m → ℝ
  | [], _ => 0
  | (c,g)::l, j => c*g j + genSum l j

theorem ray_bound {i : Fin m} (s : List (Fin m → ℝ))
    (nn : ∀ g ∈ s, ∀ j, 0 ≤ g j)
    (nz : ∀ g ∈ s, 0 < g i → 0 < Tail i g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g ∈ s, δ * g i ≤ Tail i g := by
  induction s with
  | nil => exact ⟨1,zero_lt_one,by simp⟩
  | cons g s ih =>
    obtain ⟨δ,h,k⟩ := ih (fun f a => nn f (by simp [a])) (fun f a => nz f (by simp [a]))
    have n := nn g (by simp) i
    by_cases p : 0 < g i
    · let r := Tail i g / g i
      have rp : 0 < r := div_pos (nz g (by simp) p) p
      refine ⟨min δ r,lt_min h rp,?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl|hf
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) n).trans_eq (div_mul_cancel₀ _ p.ne')
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (nn f (by simp [hf]) i)).trans (k f hf)
    have z : g i = 0 := le_antisymm (le_of_not_gt p) n
    refine ⟨δ,h,?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · rw [z,mul_zero]
      exact Finset.sum_nonneg (fun j _ => nn f hf j)
    exact k f hf

theorem preserve_bound {i : Fin m} {δ : ℝ} (s : List (ℝ × (Fin m → ℝ)))
    (h : ∀ p ∈ s, 0 ≤ p.1 ∧ δ*p.2 i ≤ Tail i p.2) :
    δ*genSum s i ≤ Tail i (genSum s) := by
  induction s with
  | nil => simp [genSum,Tail]
  | cons p s ih =>
    have k := ih (fun g e => h g (by simp [e]))
    obtain ⟨hp,b⟩ := h p (by simp)
    have e : Tail i (genSum (p::s)) = p.1*Tail i p.2 + Tail i (genSum s) := by
      simp only [Tail,genSum,Finset.sum_add_distrib,Finset.mul_sum]
    rw [e,genSum,mul_add,mul_left_comm δ]
    exact add_le_add (mul_le_mul_of_nonneg_left b hp) k

theorem generated_obstruction {C : (Fin m → ℝ) → Prop} {i : Fin m}
    (s : List (Fin m → ℝ))
    (mem : ∀ g ∈ s, C g ∧ ∀ j, 0 ≤ g j)
    (generated : ∀ g, C g → ∃ l : List (ℝ × (Fin m → ℝ)), genSum l = g ∧
      ∀ p ∈ l, 0 ≤ p.1 ∧ p.2 ∈ s)
    (fail : ¬ ∃ g, C g ∧ (∀ j, 0 ≤ g j) ∧ 0 < g i ∧ ∀ j, i < j → g j = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w, (∀ j, 0 < w j) → Tail i w < δ*w i → ¬ Feasible C w := by
  have nz (g) (e : g ∈ s) (p : 0 < g i) : 0 < Tail i g := by
    by_contra! n
    apply fail
    refine ⟨g,(mem g e).1,(mem g e).2,p,?_⟩
    intro j lt
    have b := Finset.single_le_sum (f := g) (fun k _ => (mem g e).2 k)
      (show j ∈ Finset.univ.filter (fun a => i < a) by simp [lt])
    exact le_antisymm (b.trans n) ((mem g e).2 j)
  obtain ⟨δ,h,k⟩ := ray_bound s (fun g e => (mem g e).2) nz
  refine ⟨δ,h,fun w p n => obstruction ?_ w p n⟩
  intro g c
  obtain ⟨l,r,q⟩ := generated g c
  rw [← r]
  exact preserve_bound l (fun a e => ⟨(q a e).1,k a.2 (q a e).2⟩)
end MSS.BundleCone
#check MSS.BundleCone.generated_obstruction
#print axioms MSS.BundleCone.generated_obstruction

