import MSSConvexCriterion
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
namespace MSS.BundleCone
open Finset
variable {m : ℕ} {ι : Type} [DecidableEq ι]
noncomputable section

def inc (S : ℕ → Finset ι) (a : ι → ℝ) (i : Fin m) := delta S a i.val

def cone (S : ℕ → Finset ι) (g : Fin m → ℝ) :=
  (∀ i, 0 ≤ g i) ∧ ∃ a : ι → ℝ, (∀ j, 0 ≤ a j) ∧ inc S a = g

def interiorGain (S : ℕ → Finset ι) (g : Fin m → ℝ) :=
  ∃ a : ι → ℝ, (∀ j, 0 < a j) ∧ inc S a = g

omit [DecidableEq ι] in
theorem inc_add (S : ℕ → Finset ι) (a b : ι → ℝ) (c : ℝ) (i : Fin m) :
    inc S (fun j => a j + c*b j) i = inc S a i + c*inc S b i := by
  simp only [inc,delta,bundleValue,sum_add_distrib,← mul_sum]
  ring

variable [Fintype ι]

def coords (S : ℕ → Finset ι) (a : ι → ℝ) : ι ⊕ Fin m → ℝ := Sum.elim a (inc S a)

def supp (S : ℕ → Finset ι) (m : ℕ) (a : ι → ℝ) :=
  univ.filter fun i : ι ⊕ Fin m => 0 < coords S a i

theorem generators (S : ℕ → Finset ι) (m : ℕ) :
    ∃ s : List (Fin m → ℝ), (∀ g ∈ s, cone S g ∧ ∀ i, 0 ≤ g i) ∧
    ∀ g, cone S g → ∃ l : List (ℝ × (Fin m → ℝ)), genSum l = g ∧
      ∀ p ∈ l, 0 ≤ p.1 ∧ p.2 ∈ s := by
  classical
  let ok (a : ι → ℝ) := ∀ i : ι ⊕ Fin m, 0 ≤ coords S a i
  let U := univ.filter fun t : Finset (ι ⊕ Fin m) => ∃ a, ok a ∧ supp S m a = t
  have pick (t : U) : ∃ a, ok a ∧ supp S m a = t.val := (mem_filter.mp t.property).2
  choose v hv using pick
  let s := (univ : Finset U).toList.map (fun t => (inc S (v t) : Fin m → ℝ))
  refine ⟨s,?_,?_⟩
  · intro g h
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    have z (i : Fin m) : 0 ≤ inc S (v t) i := (hv t).1 (.inr i)
    exact ⟨⟨z,v t,fun j => (hv t).1 (.inl j),rfl⟩,z⟩
  have gen (k : ℕ) (a : ι → ℝ) (ha : ok a) (hk : (supp S m a).card < k) :
      ∃ l : List (ℝ × (Fin m → ℝ)), genSum l = inc S a ∧
        ∀ p ∈ l, 0 ≤ p.1 ∧ p.2 ∈ s := by
    induction k generalizing a with
    | zero => omega
    | succ k ih =>
      let T := supp S m a
      by_cases z : T.Nonempty
      · let t : U := ⟨T,mem_filter.mpr ⟨mem_univ _,a,ha,rfl⟩⟩
        let b := v t
        have eq : supp S m b = T := (hv t).2
        have bp (i) (h : i ∈ T) : 0 < coords S b i := (mem_filter.mp (eq.symm ▸ h : i ∈ supp S m b)).2
        let rat (i : ι ⊕ Fin m) := coords S a i / coords S b i
        obtain ⟨i,hi,least⟩ := Finset.exists_min_image T rat z
        let c := rat i
        have cp : 0 < c := div_pos (mem_filter.mp hi).2 (bp i hi)
        let d := fun j => a j + (-c)*b j
        have val (j : ι ⊕ Fin m) : coords S d j = coords S a j - c*coords S b j := by
          cases j with
          | inl j => simp [coords,d,sub_eq_add_neg]
          | inr j => simpa [coords,d,sub_eq_add_neg] using inc_add S a b (-c) j
        have dp : ok d := by
          intro j
          rw [val,sub_nonneg]
          by_cases h : j ∈ T
          · exact (le_div_iff₀ (bp j h)).mp (least j h)
          have e : coords S b j ≤ 0 := le_of_not_gt fun l => h (eq ▸ (mem_filter.mpr ⟨mem_univ _,l⟩ : j ∈ supp S m b))
          exact (mul_nonpos_of_nonneg_of_nonpos cp.le e).trans (ha j)
        have lt : supp S m d ⊂ T := by
          constructor
          · intro j hj
            have w := (mem_filter.mp hj).2
            rw [val] at w
            exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt
              (mul_nonneg cp.le ((hv t).1 j)) (sub_pos.mp w)⟩
          · intro h
            have w := (mem_filter.mp (h hi)).2
            have r : c*coords S b i = coords S a i := div_mul_cancel₀ _ (bp i hi).ne'
            rw [val,r,sub_self] at w
            exact lt_irrefl _ w
        have l := card_lt_card lt
        change (supp S m d).card < (supp S m a).card at l
        obtain ⟨r,hr,mr⟩ := ih d dp (by omega)
        refine ⟨(c,inc S b)::r,?_,?_⟩
        · funext j
          rw [genSum,hr]
          unfold d
          rw [inc_add]
          ring
        · intro p hp
          rcases List.mem_cons.mp hp with rfl|e
          · exact ⟨cp.le,List.mem_map.mpr ⟨t,by simp,rfl⟩⟩
          exact mr p e
      · refine ⟨[],?_,by simp⟩
        funext i
        exact le_antisymm (ha (.inr i)) (le_of_not_gt fun l =>
          z ⟨.inr i,mem_filter.mpr ⟨mem_univ _,l⟩⟩)
  rintro _ ⟨p,a,q,rfl⟩
  exact gen _ a (by rintro (j|i); exact q j; exact p i) (Nat.lt_succ_self _)

end
end MSS.BundleCone
