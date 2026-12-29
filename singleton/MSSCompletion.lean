import Kodd.BehaviorZero

namespace MSS.Singleton
open Kodd
variable {n : ℕ}

/-- A policy selects allowed initial directions once for the entire report. -/
def localOrders (E : Finset (CompensationArc n)) (a : CompensationArc n → ℝ)
    (ha : ∀ e ∈ E, 0 < a e) (P : Ori → Prop) : Set ℕ :=
  {k | ∃ τ, P τ ∧ singletonFeasible E a ha τ k}

def fullOrders (E : Finset (CompensationArc n)) (a : CompensationArc n → ℝ)
    (P : Ori → Prop) : Set ℕ :=
  {k | ∃ τ, P τ ∧ projectsComplete E a τ k}

theorem completion {E : Finset (CompensationArc n)} {a : CompensationArc n → ℝ}
    {ha : ∀ e ∈ E, 0 < a e} {P : Ori → Prop} {d : ℕ}
    (h : IsLeast (localOrders E a ha P) d) :
    IsLeast (fullOrders E a P) (min d 1) := by
  obtain ⟨⟨τ,p,f⟩,low⟩ := h
  have high := singletonFeasible_projectsComplete f
  constructor
  · refine ⟨τ,p,?_⟩
    cases d with
    | zero => exact high
    | succ k => simpa using (complete_projection_saturation E a τ (Nat.succ_pos k)).mp high
  · rintro k ⟨σ,r,u⟩
    cases k with
    | zero =>
      have e : d ≤ 0 := low (show 0 ∈ localOrders E a ha P from
        ⟨σ,r,(projected_zero_iff_local (ha := ha)).mp u⟩)
      omega
    | succ k => omega

theorem fixedCompletion {E : Finset (CompensationArc n)} {a : CompensationArc n → ℝ}
    {ha : ∀ e ∈ E, 0 < a e} {d : ℕ} (τ : Ori)
    (h : IsLeast {k | singletonFeasible E a ha τ k} d) :
    IsLeast {k | projectsComplete E a τ k} (min d 1) := by
  simpa [fullOrders] using completion (E := E) (a := a) (ha := ha) (P := fun s => s = τ)
    (d := d) (by simpa [localOrders] using h)

end MSS.Singleton
#check MSS.Singleton.completion
#print axioms MSS.Singleton.completion
#check MSS.Singleton.fixedCompletion
#print axioms MSS.Singleton.fixedCompletion
