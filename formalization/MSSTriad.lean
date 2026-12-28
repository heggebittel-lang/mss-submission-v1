import MSSFixed
namespace MSS.PL
open Three Set
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {γ σ : ℝ}

structure Gifts (ι : Type) where
  A : ι
  B : ι
  J : ι
  ab : A ≠ B
  ja : J ≠ A
  jb : J ≠ B

structure Times3 where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 < a
  ab : a < b
  bc : b < c

variable (G : Gifts ι) (r : Times3)
omit [Fintype ι] in
theorem Gifts.ne :
    ({G.A} : Finset ι) ≠ {G.B} ∧ ({G.A} : Finset ι) ≠ {G.A,G.B} ∧
      ({G.B} : Finset ι) ≠ {G.A,G.B} := by
  refine ⟨by simp [G.ab],?_,?_⟩
  · intro e
    simpa [G.ab.symm] using Finset.ext_iff.mp e G.B
  intro e
  simpa [G.ab] using Finset.ext_iff.mp e G.A

noncomputable def Gifts.data : Report ι where
  asks j S t := j = G.J ∧ ((S = {G.A} ∧ t = r.a) ∨
    (S = {G.B} ∧ t = r.b) ∨ (S = {G.A,G.B} ∧ t = r.c))
  legal := by
    rintro j S t ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
      simp [G.ja,G.jb,r.ha,r.ha.trans r.ab,(r.ha.trans r.ab).trans r.bc]
  unique := by
    obtain ⟨a,b,c⟩ := G.ne
    rintro j S t u ⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ ⟨_,k⟩ <;>
      simp [a,b,c,a.symm,b.symm,c.symm] at k <;> exact k.symm
  nodes j := if j = G.J then [r.a,r.b,r.c] else []
  cover := by
    intro j t
    by_cases h : j = G.J <;> simp [h,exists_or]
  sorted := by intro j y; split <;> simp [Times,r.ha,r.ab,r.bc]

theorem Gifts.count : (G.data r).support.card = 3 := by
  have e : (G.data r).support = {(G.J,{G.A}),(G.J,{G.B}),(G.J,{G.A,G.B})} := by
    ext ⟨j,S⟩
    simp [Report.mem,Gifts.data,and_or_left,exists_or]
  obtain ⟨a,b,c⟩ := G.ne
  rw [e]
  simp [a,b,c]

omit [Fintype ι] in
theorem Gifts.consistent (hu : γ ≤ 1) : Permitted (G.data r) γ False := by
  let x := fun i : ι => if i = G.A then (1 : ℝ) else 2
  let V := fun S : Finset ι => ∑ i ∈ S, x i
  have h : Gain 1 V := (additive_iff V).mpr ⟨x,by
    intro i
    unfold x
    split <;> linarith,fun _ => rfl⟩
  obtain ⟨L,g,a,b,c⟩ := Three.triple (P := False) r.ha r.ab r.bc
    (show (0:ℝ) < 1 by linarith) (show (1:ℝ) < 2 by linarith)
    (show (2:ℝ) < 1+2 by linarith) (fun p => p.elim)
  refine ⟨V,fun _ => L,Adjust.relax h hu,fun _ => g,?_⟩
  rintro j S t ⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
    simp [V,x,G.ab,G.ab.symm,a,b,c]

theorem Gifts.exclude
    (e : (σ = 1 ∧ r.a < r.c-r.b) ∨ (σ = -1 ∧ r.c-r.b < γ*r.a)) :
    ¬ Fixed (G.data r) γ σ := by
  intro h
  obtain ⟨W,L,k,m,o⟩ := (fixed_curve _ _ _).mp h
  have a := o G.J {G.A} r.a ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
  have b := o G.J {G.B} r.b ⟨rfl,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  have c := o G.J {G.A,G.B} r.c ⟨rfl,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
  have hb := r.ha.trans r.ab
  have hc := hb.trans r.bc
  have m₁ := (m G.J).2.slope_mono_adjacent (le_refl (0:ℝ)) hb.le r.ha r.ab
  have m₂ := (m G.J).2.slope_mono_adjacent r.ha.le hc.le r.ab r.bc
  have d := (div_le_div_iff₀ r.ha (sub_pos.mpr r.bc)).mp
    (by simpa [a,b,c,(m G.J).1.2.2.1] using m₁.trans m₂ :
     σ * W {G.A}/r.a ≤ (σ*W {G.A,G.B}-σ*W {G.B})/(r.c-r.b))
  have x : 0 < W {G.A} := by simpa [Marg,k.zero] using k.pos G.A ∅ (by simp)
  rcases e with ⟨rfl,l⟩|⟨rfl,l⟩
  · have u := k.sub G.A ∅ {G.B} (by simp) (by simp [G.ab])
    simp [Marg,k.zero] at u
    nlinarith [mul_lt_mul_of_pos_left l x,mul_le_mul_of_nonneg_right u r.ha.le]
  have u := k.floor G.A {G.B} (by simp [G.ab])
  unfold Marg at u
  nlinarith [mul_lt_mul_of_pos_left l x,mul_le_mul_of_nonneg_right u r.ha.le]

include G in
theorem fixedExact (hg : 0 < γ) (hu : γ ≤ 1) (s : σ = 1 ∨ σ = -1) :
    IsLeast {q : ℕ | ∃ D : Report ι, D.support.card = q ∧
      Implemented D γ False ∧ ¬ Fixed D γ σ} 3 := by
  refine ⟨?_,?_⟩
  · have ex : ∃ t : Times3, (σ = 1 ∧ t.a < t.c-t.b) ∨
        (σ = -1 ∧ t.c-t.b < γ*t.a) := by
      rcases s with rfl|rfl
      · exact ⟨⟨1,2,4,by linarith,by linarith,by linarith⟩,Or.inl ⟨rfl,by dsimp; linarith⟩⟩
      exact ⟨⟨1,2,2+γ/2,by linarith,by linarith,by linarith⟩,Or.inr ⟨rfl,by dsimp; linarith⟩⟩
    obtain ⟨t,k⟩ := ex
    exact ⟨G.data t,G.count t,(implemented_iff _ _ _).mpr (G.consistent t hu),G.exclude t k⟩
  rintro q ⟨D,rfl,h,k⟩
  by_contra! l
  exact k (fixedLower D hu ((implemented_iff _ _ _).mp h) (by omega) σ)
end MSS.PL
