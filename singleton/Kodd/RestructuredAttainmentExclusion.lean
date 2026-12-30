import Kodd.RestructuredAttainmentArithmetic
import Kodd.SharpSigns

set_option autoImplicit false

namespace Kodd.Restructured

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem attainment_secant_alternation (h m : ℕ) (hh : 1 ≤ h) (hm : m = 2*h ∨ m = 2*h+1)
    (x g : ℕ → F) (hx0 : x 0 = 0) (hx1 : x 1 = 1)
    (hgap : ∀ i, 1 ≤ i → i ≤ m → 3/4 < g i ∧ g i < 5/4)
    (hpair : ∀ u, 1 ≤ u → u ≤ h → x (2*u-1) < x (2*u))
    (hnext : ∀ u, 1 ≤ u → u < h → 3*x (2*u) ≤ x (2*u+1))
    (hcap : (3/(4*(3 : F)^(h-1)))*x (2*h) ≤ 1)
    (hterminal : m = 2*h+1 → 2*x (2*h-1) ≤ x m) :
    let s := fun i => (x i-x (i-1))/g i
    ∀ i, 2 ≤ i → i ≤ m →
      (i % 2 = 0 → s i < s (i-1)) ∧ (i % 2 = 1 → s (i-1) < s i) := by
  intro s
  let A (u : ℕ) : F := 3^(u-1)
  have hA (u : ℕ) : 0 < A u := pow_pos (by norm_num) _
  have hAnext (u : ℕ) (hu : 1 ≤ u) : A (u+1) = 3*A u := by
    change (3 : F)^((u+1)-1) = 3*(3 : F)^(u-1)
    rw [show (u+1)-1 = (u-1)+1 by omega,pow_succ,mul_comm]
  have hb := attainment_bracket h hh x hx1 hpair hnext hcap
  have hm₂ : 2*h ≤ m := by rcases hm <;> omega
  have hs1 : 4/5 < s 1 := by
    have hg := hgap 1 (by omega) (by omega)
    change (4 : F)/5 < (x 1-x 0)/g 1
    rw [hx0,hx1,sub_zero]
    apply (lt_div_iff₀ (show 0 < g 1 by linarith only [hg.1])).mpr
    linarith only [hg.2]
  have hsmall (u : ℕ) (hu : 1 ≤ u) (huh : u ≤ h) : s (2*u) < 4*A u/9 :=
    attainment_even_bound (hA u) (hgap _ (by omega) (by omega)).1 (hb u hu huh).1 (hb u hu huh).2.2
  have hbig (u : ℕ) (hu : 1 ≤ u) (huh : u < h) : 8*A u/5 < s (2*u+1) := by
    have hg := hgap (2*u+1) (by omega) (by omega)
    change 8*A u/5 < (x (2*u+1)-x (2*u+1-1))/g (2*u+1)
    rw [Nat.add_sub_cancel]
    exact attainment_odd_bound (hA u) (by linarith only [hg.1]) hg.2
      ((hb u hu (by omega)).1.trans_lt (hpair u hu (by omega))) (hnext u hu huh)
  intro i hi him
  constructor
  · intro hp
    let u := i/2
    have he : i = 2*u := by dsimp [u]; omega
    have hu : 1 ≤ u := by omega
    have hu' : u ≤ h := by rcases hm <;> omega
    rw [he]
    by_cases h1 : u = 1
    · have hlt := hsmall 1 (by omega) hh
      have hlt' : s 2 < 4/9 := by simpa [A] using hlt
      rw [h1]
      exact hlt'.trans (lt_trans (by norm_num) hs1)
    · have hv : 1 ≤ u-1 := by omega
      have hprev := hbig (u-1) hv (by omega)
      have hcur := hsmall u hu hu'
      have he' : A u = 3*A (u-1) := by
        simpa only [Nat.sub_add_cancel hu] using hAnext (u-1) hv
      rw [show 2*u-1 = 2*(u-1)+1 by omega]
      refine hcur.trans (lt_trans ?_ hprev)
      rw [he']
      linarith only [hA (u-1)]
  · intro hp
    let u := i/2
    have he : i = 2*u+1 := by dsimp [u]; omega
    have hu : 1 ≤ u := by omega
    have hu' : u ≤ h := by rcases hm <;> omega
    rw [he,Nat.add_sub_cancel]
    have hcur := hsmall u hu hu'
    by_cases heq : u = h
    · have hmo : m = 2*h+1 := by rcases hm <;> omega
      have hg := hgap m (by omega) (by omega)
      have hterm := attainment_terminal_bound (hA h) (by linarith only [hg.1]) hg.2
        (hb h hh (le_refl _)).1 (hb h hh (le_refl _)).2.2 (hterminal hmo)
      have hnext' : 8*A h/15 < s (2*h+1) := by
        change 8*A h/15 < (x (2*h+1)-x (2*h+1-1))/g (2*h+1)
        rwa [Nat.add_sub_cancel,← hmo]
      rw [heq] at hcur ⊢
      exact hcur.trans (lt_trans (by linarith only [hA h]) hnext')
    · exact hcur.trans (lt_trans (by linarith only [hA u]) (hbig u hu (by omega)))

omit [IsStrictOrderedRing F] in
private theorem strict_alternating_of_index (τ : Ori) (xs : List F)
    (h : ∀ (i : ℕ) (hi : i < xs.length), forcedSign xs[i] = some (alternatingSign τ i)) :
    strictAlternatingFrom τ xs := by
  induction xs generalizing τ with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨h 0 (by simp),ih τ.flip (fun i hi => by
      rw [alternatingSign_shift]
      exact h (i+1) (by simpa using hi))⟩

/-- Appendix A.2's lower-order exclusion on the whole gap box, including
    a compatible positive assignment at a zero first difference. -/
theorem attainment_excludes_low (m : ℕ) (hm : 2 ≤ m) (s : ℕ → F) (d₁ : F)
    (h : ∀ i, 2 ≤ i → i ≤ m →
      (i % 2 = 0 → s i < s (i-1)) ∧ (i % 2 = 1 → s (i-1) < s i)) :
    ¬reversalAtMost .plus (m-2) (d₁::((List.range' 2 (m-1)).map fun i => s i-s (i-1))) := by
  intro hh
  let ds := (List.range' 2 (m-1)).map fun i => s i-s (i-1)
  have hlen : ds.length = m-1 := by simp [ds]
  have hs : strictAlternatingFrom .plus ds := by
    apply strict_alternating_of_index
    intro i hi
    have hindex : 2+i ≤ m := by omega
    have he : ds[i] = s (2+i)-s (2+i-1) := by simp [ds]
    rw [he]
    rcases (show ∃ r, i = 2*r ∨ i = 2*r+1 by exact ⟨i/2,by omega⟩) with ⟨r,hr | hr⟩
    · rw [hr,alternatingSign_even]
      exact (forcedSign_minus_iff _).mpr (sub_neg.mpr ((h _ (by omega) (by omega)).1 (by omega)))
    · rw [hr,alternatingSign_odd]
      exact (forcedSign_plus_iff _).mpr (sub_pos.mpr ((h _ (by omega) (by omega)).2 (by omega)))
  have hcount := (reversal_cons_tail_iff .plus (m-2) d₁ ds).mp hh
  have hfull := (maximal_go_iff_strictAlternating .plus ds).mpr hs
  omega

end Kodd.Restructured
