import MSSTriad
namespace MSS.PL
open Three Utility Set
variable {ι : Type} [DecidableEq ι] [Fintype ι] {γ σ : ℝ}

theorem fixedGoods (n : ℕ) (hn : 3 ≤ n) (hg : 0 < γ) (hu : γ ≤ 1)
    (s : σ = 1 ∨ σ = -1) :
    IsLeast {q : ℕ | ∃ D : Report (Fin n), D.support.card = q ∧
      Implemented D γ False ∧ ¬ Fixed D γ σ} 3 := by
  let G : Gifts (Fin n) := ⟨⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,
    by simp,by simp,by simp⟩
  exact fixedExact G hg hu s

theorem fixedOpen (G : Gifts ι) (hg : 0 < γ) (hu : γ ≤ 1)
    (s : σ = 1 ∨ σ = -1) :
    ∃ mid δ : ℝ, 0 < δ ∧ ∀ a b c : ℝ,
      1-δ < a → a < 1+δ → 2-δ < b → b < 2+δ → mid-δ < c → c < mid+δ →
      ∃ r : Times3, r.a = a ∧ r.b = b ∧ r.c = c ∧ (G.data r).support.card = 3 ∧
        Implemented (G.data r) γ False ∧ ¬ Fixed (G.data r) γ σ := by
  rcases s with rfl|rfl
  · refine ⟨4,1/8,by linarith,?_⟩
    intro a b c l u m n p q
    let r : Times3 := ⟨a,b,c,by linarith,by linarith,by linarith⟩
    exact ⟨r,rfl,rfl,rfl,G.count r,(implemented_iff _ _ _).mpr (G.consistent r hu),
      G.exclude r (Or.inl ⟨rfl,by dsimp [r]; linarith⟩)⟩
  refine ⟨2+γ/2,γ/16,by linarith,?_⟩
  intro a b c l u m n p q
  let r : Times3 := ⟨a,b,c,by linarith,by linarith,by linarith⟩
  exact ⟨r,rfl,rfl,rfl,G.count r,(implemented_iff _ _ _).mpr (G.consistent r hu),
    G.exclude r (Or.inr ⟨rfl,by dsimp [r]; nlinarith [mul_lt_mul_of_pos_left l hg]⟩)⟩

theorem twoSaturation (D : Report (Fin 2)) (h : Implemented D γ False) :
    Implemented D γ True ∧ ∀ σ, Fixed D γ σ := by
  have f := twoGoods D ((implemented_iff _ _ _).mp h)
  refine ⟨(implemented_iff _ _ _).mpr ((permitted_iff _ _).mpr ?_),f⟩
  obtain ⟨W,k,r⟩ := f 1
  exact ⟨W,fun _ => 1,k,fun _ => Or.inl rfl,r⟩

-- Additive implementation without an interaction term on any part of the domain.
noncomputable def component (x : ℝ) (L : ℝ → ℝ) (z : ℝ) :=
  x * max 0 z - L (max 0 (-z))

theorem component_spec {x : ℝ} (hx : 0 < x) {L : ℝ → ℝ} (h : Loss L) :
    Continuous (component x L) ∧ StrictMono (component x L) ∧
    component x L 0 = 0 ∧ component x L 1 = x ∧
    ∀ t : ℝ, 0 ≤ t → component x L (-t) = -L t := by
  refine ⟨?_,?_,by simp [component,h.2.2.1],by simp [component,h.2.2.1],?_⟩
  · exact (continuous_const.mul (continuous_const.max continuous_id)).sub
      (h.1.comp_continuous (continuous_const.max continuous_id.neg)
        (fun z => show (0:ℝ) ≤ max 0 (-z) from le_max_left _ _))
  · intro a b ab
    unfold component
    by_cases ha : a < 0
    · have e : max 0 (-b) < max 0 (-a) :=
        max_lt (lt_of_lt_of_le (by linarith) (le_max_right _ _))
          (lt_of_lt_of_le (by linarith) (le_max_right _ _))
      linarith [mul_le_mul_of_nonneg_left (max_le_max (le_refl (0:ℝ)) ab.le) hx.le,
        h.2.1 (le_max_left 0 (-b)) (le_max_left 0 (-a)) e]
    have a0 := le_of_not_gt ha
    rw [max_eq_right a0,max_eq_right (a0.trans ab.le),max_eq_left (neg_nonpos.mpr a0),
      max_eq_left (neg_nonpos.mpr (a0.trans ab.le))]
    linarith [mul_lt_mul_of_pos_left ab hx]
  · intro t ht
    simp [component,max_eq_left (neg_nonpos.mpr ht),max_eq_right ht]

theorem additiveRealization {W : Finset ι → ℝ} (k : Gain 1 W) {L : ι → ℝ → ℝ}
    (h : ∀ i, Loss (L i)) :
    ∃ u : ι → ℝ → ℝ, (∀ i, Continuous (u i) ∧ StrictMono (u i) ∧ u i 0 = 0 ∧
      u i 1 = W {i} ∧ ∀ t : ℝ, 0 ≤ t → u i (-t) = -L i t) ∧
    ∀ (S : Finset ι) (j : ι), j ∉ S → ∀ t : ℝ, 0 ≤ t →
      (∑ i, u i (trade S j t i)) = W S - L j t := by
  obtain ⟨x,pos,w⟩ := (additive_iff W).mp k
  let u := fun i => component (x i) (L i)
  have c (i) := component_spec (pos i) (h i)
  refine ⟨u,fun i => ?_,?_⟩
  · rw [w,Finset.sum_singleton]
    exact c i
  intro S j hj t ht
  have e (i : ι) : u i (trade S j t i) =
      (if i ∈ S then x i else 0) - (if i = j then L j t else 0) := by
    by_cases ij : i = j
    · subst i
      simpa [trade,hj,u] using (c j).2.2.2.2 t ht
    by_cases hi : i ∈ S
    · simpa [trade,hi,ij,u] using (c i).2.2.2.1
    simpa [trade,hi,ij,u] using (c i).2.2.1
  simp only [e,Finset.sum_sub_distrib]
  rw [← Finset.sum_filter]
  simp [w,Finset.sum_ite_eq']
end MSS.PL

