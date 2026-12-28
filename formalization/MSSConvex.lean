import MSSCriterion
import MSSAdjust
namespace MSS.BundleCone
variable {ι : Type} [DecidableEq ι]

def bundleValue (a : ι → ℝ) (S : Finset ι) := ∑ i ∈ S, a i

def delta (S : ℕ → Finset ι) (a : ι → ℝ) (i : ℕ) :=
    bundleValue a (S (i+1)) - bundleValue a (S i)

def ConvexFeasible (S : ℕ → Finset ι) (m : ℕ) (w : ℕ → ℝ) :=
  ∃ a : ι → ℝ, (∀ i, 0 < a i) ∧ (∀ i < m, 0 < delta S a i) ∧
    ∀ i j, i < j → j < m → delta S a i / w i ≤ delta S a j / w j

def Fresh (S : ℕ → Finset ι) (m : ℕ) :=
  ∀ k < m, ∃ x ∈ S (k+1), ∀ i ≤ k, x ∉ S i

theorem convexSufficient (S : ℕ → Finset ι) (m : ℕ) (fresh : Fresh S m)
    (w : ℕ → ℝ) (pos : ∀ i, 0 < w i) : ConvexFeasible S m w := by
  induction m with
  | zero =>
    exact ⟨fun _ => 1,fun _ => zero_lt_one,fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    obtain ⟨a,p,g,mono⟩ := ih (fun k hk => fresh k (by omega))
    obtain ⟨x,hx,old⟩ := fresh m (by omega)
    let B : ℝ := 1 + ∑ k ∈ Finset.range m, delta S a k / w k
    have nonneg (i : ℕ) (e : i ∈ Finset.range m) : 0 ≤ delta S a i / w i :=
      (div_pos (g i (Finset.mem_range.mp e)) (pos i)).le
    have bp : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg nonneg)
    let d : ℝ := max 0 (w m*B - delta S a m)
    let b := fun i => a i + if x = i then d else 0
    have eq (T : Finset ι) : bundleValue b T = bundleValue a T + if x ∈ T then d else 0 := by
      simp [bundleValue,b,Finset.sum_add_distrib,Finset.sum_ite_eq]
    have earlier (i : ℕ) (hi : i < m) : delta S b i = delta S a i := by
      unfold delta
      rw [eq,eq,if_neg (old (i+1) (by omega)),if_neg (old i (by omega))]
      simp
    have final : w m*B ≤ delta S b m := by
      unfold delta
      rw [eq,eq,if_pos hx,if_neg (old m le_rfl)]
      have e : w m*B-delta S a m ≤ d := le_max_right _ _
      unfold delta at e
      linarith
    refine ⟨b,fun i => ?_,?_,?_⟩
    · change 0 < a i + if x = i then d else 0
      split
      · exact add_pos_of_pos_of_nonneg (p i) (le_max_left _ _)
      simpa using p i
    · intro i hi
      by_cases e : i < m
      · rw [earlier i e]; exact g i e
      have : i = m := by omega
      subst i
      exact (mul_pos (pos _) bp).trans_le final
    intro i j ij hj
    have ti : i < m := by omega
    rw [earlier i ti]
    by_cases tm : j < m
    · rw [earlier j tm]; exact mono i j ij tm
    have jm : j = m := by omega
    subst j
    have l : delta S a i / w i ≤ B := by
      have e := Finset.single_le_sum nonneg (Finset.mem_range.mpr ti)
      unfold B
      linarith
    exact l.trans ((le_div_iff₀ (pos _)).mpr (by rw [mul_comm]; exact final))
end MSS.BundleCone
#check MSS.BundleCone.convexSufficient
#print axioms MSS.BundleCone.convexSufficient
