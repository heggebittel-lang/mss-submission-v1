import MSSKink
namespace MSS.Unit
open PL
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem threeExact (A j k : ι) (aj : A ≠ j) (ak : A ≠ k) (jk : j ≠ k) :
    IsLeast {q : ℕ | ∃ D : Report ι, D.support.card = q ∧ Space.Single D ∧
      Space.Consistent D ∧ ((∀ v, Representation D j v → v (some j) < v none) ∨
        (∀ v, Representation D j v → v none < v (some j)))} 3 := by
  classical
  let ask (p : ι) (S : Finset ι) (t : ℝ) :=
    (p = j ∧ S = {A} ∧ t = 1) ∨ (p = k ∧ S = {A} ∧ t = 2) ∨ (p = k ∧ S = {j} ∧ t = 1)
  let D : Report ι := {
    asks := ask
    legal := by
      rintro p S t (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> norm_num [aj.symm,ak.symm,jk.symm]
    unique := by
      intro p S t u a b
      unfold ask at a b
      have e : ({A} : Finset ι) ≠ {j} := by simp [aj]
      grind
    nodes := fun p => if p = j then [1] else if p = k then [1,2] else []
    cover := by
      intro p t
      by_cases h : p = j
      · simp [h,ask,jk]
      by_cases l : p = k
      · simp [l,ask,jk.symm,exists_or,or_comm]
      simp [ask,h,l]
    sorted := by intro p y; split_ifs <;> norm_num [Times] }
  let g (i : ι) : ℝ := if i = A then 2 else 1
  let m (i : ι) : ℝ := if i = j then 2 else 1
  have mp (i) : 0 < m i := by unfold m; split <;> norm_num
  have c : Space.Consistent D := by
    refine ⟨fun S => ∑ i ∈ S, g i,fun p t => m p*t,by simp,?_,?_,?_⟩
    · intro i S hi
      dsimp only
      rw [Finset.sum_insert hi]
      have gp : 0 < g i := by unfold g; split <;> norm_num
      linarith
    · intro i
      refine ⟨by fun_prop,fun _ _ _ _ lt => mul_lt_mul_of_pos_left lt (mp i),mul_zero _,?_⟩
      intro M
      refine ⟨max 1 (M/m i+1),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
      dsimp only
      rw [mul_comm,← div_lt_iff₀ (mp i)]
      exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    · intro p S t h
      change ask p S t at h
      rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp [g,m,jk.symm,aj.symm]
  have s : Space.Single D := by
    intro p S t h
    change ask p S t at h
    rcases h with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> exact ⟨_,rfl⟩
  have f := strictThree (D := D) (j := j) (k := k) (A := A) (u := 1) (v := 2) (w := 1)
    (Or.inl ⟨rfl,rfl,rfl⟩) (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
    (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)) le_rfl (by norm_num)
  refine ⟨⟨D,le_antisymm ?_ (threeLower D j s c (Or.inl f)),s,c,Or.inl f⟩,?_⟩
  · let T : Finset (ι × Finset ι) := {(j,{A}),(k,{A}),(k,{j})}
    have u : D.support ⊆ T := by
      rintro ⟨p,S⟩ h
      obtain ⟨t,a⟩ := (D.mem p S).mp h
      change ask p S t at a
      rcases a with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> simp [T]
    exact (Finset.card_le_card u).trans (by simp [T,jk,aj])
  · rintro _ ⟨E,rfl,s',c',f'⟩
    exact threeLower E j s' c' f'
end MSS.Unit
#check MSS.Unit.threeExact
#print axioms MSS.Unit.threeExact
