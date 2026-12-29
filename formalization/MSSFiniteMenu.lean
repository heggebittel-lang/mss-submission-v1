import MSSSaturation

namespace MSS.Space
open PL
variable {ι E : Type} [DecidableEq ι] [Fintype ι]

/-- A single exact completion is used at all quoted prices for a repeated trade. -/
def Compatible (pay : E → ι) (gift : E → Finset ι) (price : E → ℝ)
    (answer : E → Bool) (D : Report ι) :=
  ∀ i, ∃ t, D.asks (pay i) (gift i) t ∧ (if answer i then price i ≤ t else t ≤ price i)

theorem finiteMenu [Fintype E] (pay : E → ι) (gift : E → Finset ι) (price : E → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ answer : E → Bool,
      (∃ D, Compatible pay gift price answer D ∧ Consistent D) →
      ∃ D, Compatible pay gift price answer D ∧ ∀ γ : ℝ, 0 < γ → γ ≤ ε → Fixed D γ (-1) := by
  classical
  let P := Compatible pay gift price
  suffices e : ∀ s : Finset (E → Bool), ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ b ∈ s,
      (∃ D, P b D ∧ Consistent D) →
      ∃ D, P b D ∧ ∀ γ : ℝ, 0 < γ → γ ≤ ε → Fixed D γ (-1) by
    simpa [P] using e Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,le_rfl,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨r,rp,ru,h⟩ := ih
    by_cases ok : ∃ D, P a D ∧ Consistent D
    · obtain ⟨D,c,g⟩ := ok
      obtain ⟨d,dp,_,W,k,m⟩ := endogenous D g
      refine ⟨min r d,lt_min rp dp,(min_le_left _ _).trans ru,?_⟩
      intro b hb f
      rcases Finset.mem_insert.mp hb with rfl|hh
      · refine ⟨D,c,fun γ _ hg => ⟨W,⟨k.zero,k.pos,k.sub,?_⟩,m⟩⟩
        intro i S n
        have pos : 0 < W {i} := by simpa [Marg,k.zero] using k.pos i ∅ (by simp)
        exact (mul_le_mul_of_nonneg_right (hg.trans (min_le_right _ _)) pos.le).trans (k.floor i S n)
      · obtain ⟨F,p,u⟩ := h b hh f
        exact ⟨F,p,fun γ g l => u γ g (l.trans (min_le_left _ _))⟩
    · refine ⟨r,rp,ru,?_⟩
      intro b hb f
      rcases Finset.mem_insert.mp hb with rfl|hh
      · exact (ok f).elim
      · exact h b hh f

end MSS.Space
#check MSS.Space.finiteMenu
#print axioms MSS.Space.finiteMenu
