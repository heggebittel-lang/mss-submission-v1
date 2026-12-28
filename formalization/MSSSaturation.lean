import MSSScale
namespace MSS.Space
open Filter Real PL Utility
variable {ι : Type} [DecidableEq ι] [Fintype ι] {W : Finset ι → ℝ}

omit [Fintype ι] in
theorem incMono (h : Inc W) {S T : Finset ι} (st : S ⊆ T) : W S ≤ W T := by
  have all (R : Finset ι) : W S ≤ W (R ∪ S) := by
    induction R using Finset.induction_on with
    | empty => simp
    | @insert i R _ ih =>
      rw [Finset.insert_union]
      by_cases e : i ∈ R ∪ S
      · rwa [Finset.insert_eq_of_mem e]
      exact ih.trans (h i _ e).le
  simpa [Finset.union_eq_left.mpr st] using all T

theorem submodular (h : Inc W) (hz : W ∅ = 0) :
    ∀ᶠ k : ℝ in atTop, Gain 0 (fun S => scale (-1) k (W S)) := by
  have sep : ∀ᶠ k : ℝ in atTop, ∀ S T : Finset ι, W S < W T →
      2 * exp (k*(-W T)) ≤ exp (k*(-W S)) := by
    apply eventually_all.mpr
    intro S
    apply eventually_all.mpr
    intro T
    by_cases e : W S < W T
    · filter_upwards [big (neg_lt_neg e) 1 1 zero_lt_one] with k l
      intro _
      linarith
    exact Eventually.of_forall (fun _ v => (e v).elim)
  filter_upwards [sep,eventually_gt_atTop (0:ℝ)] with k g hk
  have m := increasing (σ := -1) (Or.inr rfl) hk
  refine ⟨by simp [hz,zero],fun i S hi => sub_pos.mpr (m (h i S hi)),?_,?_⟩
  · intro i S T st nt
    by_cases e : T ⊆ S
    · rw [Finset.Subset.antisymm st e]
    obtain ⟨j,jt,js⟩ := Finset.not_subset.mp e
    have p := (h j S js).trans_le (incMono h (Finset.insert_subset jt st))
    have q := h i S (fun l => nt (st l))
    simp only [Marg,scale,neg_one_mul]
    linarith [g S T p,g S (insert i S) q,exp_pos (k*(-W (insert i T)))]
  intro i T nt
  rw [zero_mul]
  exact (sub_pos.mpr (m (h i T nt))).le
end MSS.Space

namespace MSS.Space
open Filter PL Utility Three
variable {ι : Type} [DecidableEq ι] [Fintype ι] {γ σ : ℝ}

def Consistent (D : Report ι) :=
  ∃ (W : Finset ι → ℝ) (L : ι → ℝ → ℝ), W ∅ = 0 ∧ Inc W ∧
    (∀ j, Loss (L j)) ∧ ∀ j S t, D.asks j S t → L j t = W S

def Single (D : Report ι) := ∀ j S t, D.asks j S t → ∃ i, S = {i}

omit [Fintype ι] in
theorem weaken {D : Report ι} (h : Permitted D γ False) : Consistent D := by
  obtain ⟨W,L,k,m,o⟩ := h
  exact ⟨W,L,k.zero,fun i S hi => sub_pos.mp (k.pos i S hi),fun j => (m j).1,o⟩

omit [DecidableEq ι] in
theorem simultaneous (D : Report ι) (s : σ = 1 ∨ σ = -1) {L : ι → ℝ → ℝ}
    (m : ∀ j, Loss (L j)) :
    ∀ᶠ k : ℝ in atTop, ∀ j, Test σ ((D.nodes j).map (fun t => (t,scale σ k (L j t)))) :=
  eventually_all.mpr (fun j => test s (L j) (m j) _ (D.sorted j (L j)))

theorem singleton (D : Report ι) (u : Single D) (h : Consistent D)
    (hu : γ ≤ 1) (s : σ = 1 ∨ σ = -1) : Fixed D γ σ := by
  obtain ⟨W,L,z,i,m,o⟩ := h
  obtain ⟨k,hk,q⟩ := ((eventually_gt_atTop (0:ℝ)).and (simultaneous D s m)).exists
  let x := fun j => scale σ k (W {j})
  let V := fun S : Finset ι => ∑ j ∈ S, x j
  have v : Gain 1 V := by
    apply (additive_iff V).mpr
    refine ⟨x,?_,fun _ => rfl⟩
    intro j
    have l := increasing s hk (i j ∅ (by simp))
    simpa [x,z,zero] using l
  have g := Adjust.relax v hu
  refine ⟨V,g,(full D _ (fun j S hj => sub_pos.mp (g.pos j S hj)) g.zero).mp
    ⟨fun j t => scale σ k (L j t),?_,q⟩⟩
  intro j S t e
  obtain ⟨a,rfl⟩ := u j S t e
  simp [V,x,o j _ t e]

theorem zeroConcave (D : Report ι) (h : Consistent D) : Fixed D 0 (-1) := by
  obtain ⟨W,L,z,i,m,o⟩ := h
  obtain ⟨k,g,q⟩ := ((submodular i z).and
    (simultaneous D (σ := -1) (Or.inr rfl) m)).exists
  refine ⟨_,g,(full D _ (fun j S hj => sub_pos.mp (g.pos j S hj)) g.zero).mp
    ⟨fun j t => scale (-1) k (L j t),?_,q⟩⟩
  intro j S t e
  exact congrArg (scale (-1) k) (o j S t e)

theorem free_of_fixed {D : Report ι} (s : σ = 1 ∨ σ = -1) (f : Fixed D γ σ) :
    Implemented D γ True := by
  obtain ⟨W,k,m⟩ := f
  exact (implemented_iff _ _ _).mpr ((permitted_iff _ _).mpr ⟨W,fun _ => σ,k,fun _ => s,m⟩)

theorem singleBoth (D : Report ι) (u : Single D) (h : Consistent D) (hu : γ ≤ 1) :
    Fixed D γ 1 ∧ Fixed D γ (-1) ∧ Implemented D γ True := by
  have a := singleton D u h hu (σ := 1) (Or.inl rfl)
  exact ⟨a,singleton D u h hu (Or.inr rfl),free_of_fixed (Or.inl rfl) a⟩

theorem zeroSaturation (D : Report ι) (h : Consistent D) :
    Fixed D 0 (-1) ∧ Implemented D 0 True :=
  ⟨zeroConcave D h,free_of_fixed (Or.inr rfl) (zeroConcave D h)⟩
end MSS.Space

namespace MSS.Space
open Filter PL Utility
variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem positiveFloor {W : Finset ι → ℝ} (h : Gain 0 W) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ Gain γ W := by
  have e : ∀ᶠ k : ℝ in atTop, ∀ i S, i ∉ S → W {i} ≤ k * Marg W i S := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro S
    by_cases n : i ∉ S
    · filter_upwards [eventually_ge_atTop (W {i}/Marg W i S)] with k l
      exact fun _ => (div_le_iff₀ (h.pos i S n)).mp l
    exact Eventually.of_forall (fun _ hn => (n hn).elim)
  obtain ⟨k,p,r⟩ := ((eventually_ge_atTop (1:ℝ)).and e).exists
  have kp : 0 < k := zero_lt_one.trans_le p
  refine ⟨1/k,one_div_pos.mpr kp,(div_le_one kp).mpr p,h.zero,h.pos,h.sub,?_⟩
  intro i S n
  rw [one_div,inv_mul_le_iff₀ kp]
  exact r i S n

theorem endogenous (D : Report ι) (h : Consistent D) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ Fixed D γ (-1) := by
  obtain ⟨W,k,m⟩ := zeroConcave D h
  obtain ⟨γ,l,u,g⟩ := positiveFloor k
  exact ⟨γ,l,u,W,g,m⟩

theorem convexZero (G : Gifts ι) :
    IsLeast {q : ℕ | ∃ D : Report ι, D.support.card = q ∧
      Implemented D 0 False ∧ ¬ Fixed D 0 1} 3 := by
  let t : Times3 := ⟨1,2,4,by linarith,by linarith,by linarith⟩
  refine ⟨⟨G.data t,G.count t,(implemented_iff _ _ _).mpr (G.consistent t zero_le_one),
    G.exclude t (Or.inl ⟨rfl,by dsimp [t]; linarith⟩)⟩,?_⟩
  rintro q ⟨D,rfl,r,n⟩
  by_contra! l
  exact n (fixedLower D zero_le_one ((implemented_iff _ _ _).mp r) (by omega) 1)
theorem noSingle (γ : ℝ) (hu : γ ≤ 1) :
    {q : ℕ | ∃ D : Report ι, Single D ∧ D.support.card = q ∧ Implemented D γ False ∧
      (¬ Fixed D γ 1 ∨ ¬ Fixed D γ (-1) ∨ ¬ Implemented D γ True)} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro q ⟨D,s,_,c,n⟩
  obtain ⟨a,b,d⟩ := singleBoth D s (weaken ((implemented_iff _ _ _).mp c)) hu
  rcases n with n|n|n
  · exact n a
  · exact n b
  exact n d

theorem noZero :
    {q : ℕ | ∃ D : Report ι, D.support.card = q ∧ Implemented D 0 False ∧
      (¬ Fixed D 0 (-1) ∨ ¬ Implemented D 0 True)} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro q ⟨D,_,c,n⟩
  obtain ⟨a,b⟩ := zeroSaturation D (weaken ((implemented_iff _ _ _).mp c))
  exact n.elim (fun e => e a) (fun e => e b)
end MSS.Space
#check MSS.Space.noSingle
#print axioms MSS.Space.noSingle
#check MSS.Space.noZero
#print axioms MSS.Space.noZero
#check MSS.Space.zero
#print axioms MSS.Space.zero
#check MSS.Space.increasing
#print axioms MSS.Space.increasing
#check MSS.Space.big
#print axioms MSS.Space.big
#check MSS.Space.adjacent
#print axioms MSS.Space.adjacent
#check MSS.Space.run
#print axioms MSS.Space.run
#check MSS.Space.test
#print axioms MSS.Space.test
#check MSS.Space.incMono
#print axioms MSS.Space.incMono
#check MSS.Space.submodular
#print axioms MSS.Space.submodular
#check MSS.Space.weaken
#print axioms MSS.Space.weaken
#check MSS.Space.simultaneous
#print axioms MSS.Space.simultaneous
#check MSS.Space.singleton
#print axioms MSS.Space.singleton
#check MSS.Space.zeroConcave
#print axioms MSS.Space.zeroConcave
#check MSS.Space.free_of_fixed
#print axioms MSS.Space.free_of_fixed
#check MSS.Space.singleBoth
#print axioms MSS.Space.singleBoth
#check MSS.Space.zeroSaturation
#print axioms MSS.Space.zeroSaturation
#check MSS.Space.positiveFloor
#print axioms MSS.Space.positiveFloor
#check MSS.Space.endogenous
#print axioms MSS.Space.endogenous
#check MSS.Space.convexZero
#print axioms MSS.Space.convexZero
