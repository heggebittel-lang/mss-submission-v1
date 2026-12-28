import MSSConvex
namespace MSS.BundleCone
variable {ι : Type} [DecidableEq ι]

def prior (S : ℕ → Finset ι) : ℕ → Finset ι
  | 0 => ∅
  | n+1 => prior S n ∪ S (n+1)

theorem memPrior (S : ℕ → Finset ι) (n : ℕ) (i : ι) :
    i ∈ prior S n ↔ ∃ k, k < n ∧ i ∈ S (k+1) := by
  induction n with
  | zero => simp [prior]
  | succ n ih =>
    rw [prior,Finset.mem_union,ih]
    constructor
    · rintro (⟨k,h,e⟩|e)
      · exact ⟨k,by omega,e⟩
      exact ⟨n,by omega,e⟩
    rintro ⟨k,h,e⟩
    by_cases l : k < n
    · exact Or.inl ⟨k,l,e⟩
    have : k = n := by omega
    subst k
    exact Or.inr e

theorem priorBound (S : ℕ → Finset ι) (a : ι → ℝ) (pos : ∀ i, 0 < a i) (k : ℕ) :
    bundleValue a (prior S k) ≤ ∑ j ∈ Finset.range k, bundleValue a (S (j+1)) := by
  induction k with
  | zero => simp [prior,bundleValue]
  | succ k ih =>
    rw [prior,Finset.sum_range_succ]
    have un : bundleValue a (prior S k ∪ S (k+1)) ≤ bundleValue a (prior S k)+bundleValue a (S (k+1)) := by
      unfold bundleValue
      have e := Finset.sum_union_inter (s₁ := prior S k) (s₂ := S (k+1)) (f := a)
      linarith [Finset.sum_nonneg (s := prior S k ∩ S (k+1)) (f := a) (fun i _ => (pos i).le)]
    exact un.trans (add_le_add_left ih _)

omit [DecidableEq ι] in
theorem telescope (S : ℕ → Finset ι) (a : ι → ℝ) (k : ℕ) (s : S 0 = ∅) :
    (∑ j ∈ Finset.range k, delta S a j) = bundleValue a (S k) := by
  induction k with
  | zero => simp [s,bundleValue]
  | succ k ih => rw [Finset.sum_range_succ,ih,delta]; ring

theorem convexObstruction (S : ℕ → Finset ι) (m k : ℕ) (hm : k < m)
    (s : S 0 = ∅) (cover : S (k+1) ⊆ prior S k) (w : ℕ → ℝ)
    (pos : ∀ i, 0 < w i)
    (wide : (k : ℝ)*(∑ j ∈ Finset.range k,w j) < w k) :
    ¬ ConvexFeasible S m w := by
  rintro ⟨a,p,g,mono⟩
  have c := (Finset.sum_le_sum_of_subset_of_nonneg (f := a) cover (fun i _ _ => (p i).le)).trans
     (priorBound S a p k)
  have inc (i j : ℕ) (e : i ≤ j) (b : j ≤ k+1) : bundleValue a (S i) ≤ bundleValue a (S j) := by
    induction j with
    | zero =>
      have z : i = 0 := by omega
      rw [z]
    | succ j ih =>
      by_cases h : i = j+1
      · subst i; exact le_rfl
      exact (ih (by omega) (by omega)).trans (sub_pos.mp (g j (by omega))).le
  have level : bundleValue a (S (k+1)) ≤ (k : ℝ)*bundleValue a (S k) := by
    apply c.trans
    calc
      _ ≤ ∑ _j ∈ Finset.range k, bundleValue a (S k) := by
        exact Finset.sum_le_sum (fun j e => inc (j+1) k (by have := Finset.mem_range.mp e; omega) (by omega))
      _ = _ := by simp [nsmul_eq_mul]
  have bound : bundleValue a (S k) ≤ (delta S a k/w k)*(∑ j ∈ Finset.range k,w j) := by
    rw [← telescope S a k s,Finset.mul_sum]
    exact Finset.sum_le_sum (fun j e => (div_le_iff₀ (pos j)).mp (mono j k (Finset.mem_range.mp e) hm))
  have big := mul_lt_mul_of_pos_left wide (div_pos (g k hm) (pos k))
  rw [div_mul_cancel₀ _ (pos k).ne'] at big
  have calcBound : (k : ℝ)*bundleValue a (S k) ≤
      (delta S a k/w k)*((k : ℝ)*(∑ j ∈ Finset.range k, w j)) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)
  have nn : 0 ≤ bundleValue a (S k) := Finset.sum_nonneg (fun i _ => (p i).le)
  have contra := (level.trans calcBound).trans_lt big
  unfold delta at contra
  linarith

theorem convexCriterion (S : ℕ → Finset ι) (m : ℕ) (s : S 0 = ∅) :
    (∀ w, (∀ i, 0 < w i) → ConvexFeasible S m w) ↔ Fresh S m := by
  refine ⟨?_,convexSufficient S m⟩
  intro fit k hk
  by_contra fail
  have c : S (k+1) ⊆ prior S k := by
    intro x hx
    rw [memPrior]
    by_contra n
    apply fail
    refine ⟨x,hx,fun j hj e => n ?_⟩
    cases j with
    | zero => simp [s] at e
    | succ i => exact ⟨i,by omega,e⟩
  let w : ℕ → ℝ := fun j => if j = k then (k : ℝ)*k+1 else 1
  have p (j : ℕ) : 0 < w j := by unfold w; split <;> positivity
  have e : (∑ j ∈ Finset.range k,w j) = (k : ℝ) := by
    calc
      _ = ∑ _j ∈ Finset.range k,(1:ℝ) := Finset.sum_congr rfl (fun j h => by
        simp [w,(Finset.mem_range.mp h).ne])
      _ = _ := by simp
  exact convexObstruction S m k hk s c w p (by rw [e]; simp [w]) (fit w p)
end MSS.BundleCone
#check MSS.BundleCone.convexCriterion
#print axioms MSS.BundleCone.convexCriterion

