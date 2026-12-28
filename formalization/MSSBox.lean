import MSSFour
namespace MSS
variable {ι : Type} [DecidableEq ι] {A B C : ι} {γ a q p v : ℝ}

theorem additive_iff (W : Finset ι → ℝ) :
    Gain 1 W ↔ ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ S, W S = ∑ i ∈ S, x i := by
  constructor
  · intro h
    refine ⟨fun i => W {i}, fun i => ?_, fun S => ?_⟩
    · simpa [Marg,h.zero] using h.pos i ∅ (by simp)
    · induction S using Finset.induction_on with
      | empty => simpa using h.zero
      | @insert i S hi ih =>
        have l := h.floor i S hi
        have u := h.sub i ∅ S (by simp) hi
        simp [Marg,h.zero] at l u
        rw [Finset.sum_insert hi, ← ih]
        linarith
  · rintro ⟨x,h,e⟩
    have m (i : ι) (S : Finset ι) (hn : i ∉ S) : Marg W i S = x i := by
      rw [Marg,e,e,Finset.sum_insert hn,add_sub_cancel_right]
    constructor
    · simp [e]
    · intro i S hn; rw [m i S hn]; exact h i
    · intro i S T st hn; rw [m i T hn,m i S (fun e => hn (st e))]
    · intro i T hn; rw [m i T hn]; simp [e]

theorem forced_peak (t : Trio A B C) (ha : 0 < a) (hq : 0 < q) (hv : 0 < v)
    (l : q ≤ γ*a) (u : q ≤ v) {W : Finset ι → ℝ} (h : Gain γ W)
    (z : W {A,C} < W {B,C}) :
    W {A}/a < (W {A,B}-W {A})/q ∧
    (W {B,C}-W {A,C})/v < (W {A,B}-W {A})/q := by
  have x : 0 < W {A} := by simpa [Marg,h.zero] using h.pos A ∅ (by simp)
  have k := key t h
  have e := necessary (v := v) ha x (sub_pos.mpr z) k.1 k.2 hq
  exact ⟨lt_of_not_ge (fun s => (not_lt_of_ge l) (e.2 ((div_le_div_iff₀ hq ha).mp s))),
         lt_of_not_ge (fun s => (not_lt_of_ge u) (e.1 ((div_le_div_iff₀ hq hv).mp s)))⟩

def Box (A B C : ι) (γ a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : ℝ) :=
  ∀ a b c d : ℝ, a₀ ≤ a → a ≤ a₁ → b₀ ≤ b → b ≤ b₁ →
    c₀ ≤ c → c ≤ c₁ → d₀ ≤ d → d ≤ d₁ → Reject A B C γ a b c d

theorem joint (t : Trio A B C) (hg : 0 ≤ γ) (hu : γ ≤ 1)
    {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : ℝ}
    (h : 0 < a₀) (aa : a₀ ≤ a₁) (ab : a₁ < b₀) (bb : b₀ ≤ b₁)
    (bc : b₁ < c₀) (cc : c₀ ≤ c₁) (cd : c₁ < d₀) (dd : d₀ ≤ d₁) :
    Box A B C γ a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ ↔
      b₁-a₀ ≤ γ*a₀ ∧ b₁-a₀ ≤ d₀-c₁ := by
  constructor
  · intro e
    exact (reject_iff t hg hu h (aa.trans_lt (ab.trans_le bb)) (bc.trans_le cc) cd).mp
      (e a₀ b₁ c₁ d₀ le_rfl aa bb le_rfl cc le_rfl le_rfl dd)
  · intro e a b c d la ua lb ub lc uc ld ud
    exact (reject_iff t hg hu (h.trans_le la) (ua.trans_lt (ab.trans_le lb))
      (ub.trans_lt (bc.trans_le lc)) (uc.trans_lt (cd.trans_le ld))).mpr
      ((corner hg).mpr e a b c d la ub uc ld)

theorem sam (t : Trio A B C) (hg : 0 ≤ γ) (hu : γ ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ε < 1/2) :
    Box A B C γ (2-ε) (2+ε) (3-ε) (3+ε) (4-ε) (4+ε) (6-ε) (6+ε) ↔
    1/2 ≤ γ ∧ ε ≤ min ((2*γ-1)/(2+γ)) (1/4) := by
  rw [joint t hg hu (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith),
    show 3+ε-(2-ε) = 1+2*ε by linarith, show 6-ε-(4+ε) = 2-2*ε by linarith]
  exact tolerance hg he
end MSS
