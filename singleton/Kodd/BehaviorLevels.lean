import Kodd.BehaviorGaps
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option autoImplicit false

namespace Kodd

private structure ReprofiledLevels (τ : Ori) (r : ℝ) (N : ℕ) (old new : ℕ → ℝ) : Prop where
  strict : StrictMono new
  first : new 0 = old 0
  second : new 1 = old 1
  move : ∀ k < N, compatibleEntry (old k - new k) τ
  gap : ∀ i j k, i < j → j < k → k < N →
    FavorableGap τ r (new j-new i) (new k-new j)
  rational : (∀ k < N, RationalValue (old k)) → ∀ k, RationalValue (new k)

private theorem reprofile_levels (τ : Ori) (r : ℝ) (hr : 0 < r)
    (N : ℕ) (hN : 3 ≤ N) (y : ℕ → ℝ)
    (hy : ∀ {i j}, i < j → j < N → y i < y j) :
    ∃ z, ReprofiledLevels τ r N y z := by
  let g := y 1-y 0
  have hg : 0 < g := sub_pos.mpr (hy (by decide) (by omega))
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hbase : y 0 + g = y 1 := by dsimp [g]; ring
  cases τ with
  | plus =>
    let bound := min 1 (min (r/(N : ℝ)) ((y 2-y 1)/(g*(N : ℝ))))
    have h2 : 0 < y 2-y 1 := sub_pos.mpr (hy (by decide) (by omega))
    have hbound : 0 < bound := lt_min zero_lt_one (lt_min (div_pos hr hN') (div_pos h2 (mul_pos hg hN')))
    obtain ⟨q,hq,hqd⟩ := exists_rat_btwn hbound
    let t : ℝ := q
    have ht : 0 < t := hq
    have hd : t ≤ bound := hqd.le
    have ht₁ : t ≤ 1 := hd.trans (min_le_left _ _)
    have htr : (N : ℝ)*t ≤ r := by
      rw [mul_comm]
      exact (le_div_iff₀ hN').mp (hd.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hta : g * ((N : ℝ)*t) ≤ y 2-y 1 := by
      have hh := (le_div_iff₀ (mul_pos hg hN')).mp
        (show t ≤ (y 2-y 1)/(g*(N : ℝ)) from hd.trans ((min_le_right _ _).trans (min_le_right _ _)))
      nlinarith only [hh]
    refine ⟨reprofileLevel (y 0) g t,reprofileLevel_strictMono _ hg ht,
      reprofileLevel_zero _ _ _, (reprofileLevel_one _ _ _).trans hbase, ?_, ?_,?_⟩
    · intro k hk
      change 0 ≤ y k - reprofileLevel (y 0) g t k
      by_cases h0 : k = 0
      · subst k
        simp
      by_cases h1 : k = 1
      · subst k
        rw [reprofileLevel_one,hbase,sub_self]
      have h2k : y 2 ≤ y k := by
        rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hlt
        · exact le_rfl
        · exact (hy hlt hk).le
      have h := reprofileLevel_upper (x := y 0) hg.le ht ht₁ (show 1 ≤ k by omega) hk.le
      rw [hbase] at h
      linarith
    · intro i j k hij hjk hk
      exact reprofileLevel_shrinking hg.le ht ht₁ hr.le htr hij hjk hk.le
    · intro hyq k
      exact reprofileLevel_rational (hyq 0 (by omega)) ((hyq 1 (by omega)).sub (hyq 0 (by omega)))
        ⟨q,rfl⟩ k
  | minus =>
    let bound := max 1 (max ((N : ℝ)/r) ((y (N-1)-y 1)/g))
    obtain ⟨q,hq⟩ := exists_rat_gt bound
    let t : ℝ := q
    have hd : bound ≤ t := hq.le
    have ht₁ : 1 ≤ t := (le_max_left _ _).trans hd
    have ht : 0 < t := zero_lt_one.trans_le ht₁
    have htr : (N : ℝ) ≤ r*t := by
      rw [mul_comm]
      exact (div_le_iff₀ hr).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hd))
    have hta : y (N-1)-y 1 ≤ g*t := by
      rw [mul_comm]
      exact (div_le_iff₀ hg).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hd))
    refine ⟨reprofileLevel (y 0) g t,reprofileLevel_strictMono _ hg ht,
      reprofileLevel_zero _ _ _, (reprofileLevel_one _ _ _).trans hbase, ?_, ?_,?_⟩
    · intro k hk
      change y k - reprofileLevel (y 0) g t k ≤ 0
      by_cases h0 : k = 0
      · subst k
        simp
      by_cases h1 : k = 1
      · subst k
        rw [reprofileLevel_one,hbase,sub_self]
      have h2k : y k ≤ y (N-1) := by
        rcases eq_or_lt_of_le (show k ≤ N-1 by omega) with rfl | hlt
        · exact le_rfl
        · exact (hy hlt (by omega)).le
      have h := reprofileLevel_lower (x := y 0) hg.le ht (show 1 < k by omega)
      rw [hbase] at h
      linarith
    · intro i j k hij hjk hk
      exact reprofileLevel_growing hg.le ht₁ hr.le htr hij hjk hk.le
    · intro hyq k
      exact reprofileLevel_rational (hyq 0 (by omega)) ((hyq 1 (by omega)).sub (hyq 0 (by omega)))
        ⟨q,rfl⟩ k

variable {n : ℕ}

def BottomTwo (α : Fin n → ℝ) (i : Fin n) : Prop :=
  ∀ u v, α u < α v → ¬α v < α i

structure ReprofiledGains (τ : Ori) (r : ℝ) (α β : Fin n → ℝ) : Prop where
  pos : ∀ i, 0 < β i
  order : ∀ i j, β i < β j ↔ α i < α j
  anchor : ∀ i, BottomTwo α i → β i = α i
  move : ∀ i, compatibleEntry (α i-β i) τ
  gap : ∀ i j k, α i < α j → α j < α k →
    FavorableGap τ r (β j-β i) (β k-β j)
  rational : (∀ i, RationalValue (α i)) → ∀ i, RationalValue (β i)

theorem ReprofiledGains.eq_iff {τ : Ori} {r : ℝ} {α β : Fin n → ℝ}
    (h : ReprofiledGains τ r α β) (i j : Fin n) : β i = β j ↔ α i = α j := by
  have hle (i j : Fin n) : β i ≤ β j ↔ α i ≤ α j :=
    not_lt.symm.trans ((not_congr (h.order j i)).trans not_lt)
  simp only [le_antisymm_iff,hle]

/-- Preserve the bottom two distinct levels, all ties, and all strict
    comparisons. Move every coordinate in the favorable direction. -/
theorem reprofile_gains (τ : Ori) (r : ℝ) (hr : 0 < r)
    (α : Fin n → ℝ) (ha : ∀ i, 0 < α i) : ∃ β, ReprofiledGains τ r α β := by
  classical
  let levels := Finset.univ.image α
  let N := levels.card
  let e := levels.orderIsoOfFin (rfl : levels.card = N)
  let pt (i : Fin n) : levels := ⟨α i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  let rank (i : Fin n) : Fin N := e.symm (pt i)
  let y (k : ℕ) : ℝ := if hk : k < N then (e ⟨k,hk⟩).val else 0
  have hrank (i j : Fin n) : (rank i).val < (rank j).val ↔ α i < α j :=
    e.symm.lt_iff_lt
  have hy_rank (i : Fin n) : y (rank i).val = α i := by
    simp only [y,dif_pos (rank i).isLt]
    exact congrArg Subtype.val (e.apply_symm_apply (pt i))
  by_cases hN : 3 ≤ N
  · have hy : ∀ {i j}, i < j → j < N → y i < y j := by
      intro i j hij hj
      have hi : i < N := hij.trans hj
      simp only [y,dif_pos hi,dif_pos hj]
      exact e.strictMono (show (⟨i,hi⟩ : Fin N) < ⟨j,hj⟩ from hij)
    have hy_all (k : ℕ) (hk : k < N) : ∃ i : Fin n, α i = y k := by
      have hm : y k ∈ levels := by simpa only [y,dif_pos hk] using (e ⟨k,hk⟩).property
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
      exact ⟨i,hi⟩
    obtain ⟨z,hz⟩ := reprofile_levels τ r hr N hN y hy
    refine ⟨fun i => z (rank i).val,?_,?_,?_,?_,?_,?_⟩
    · obtain ⟨i,hi⟩ := hy_all 0 (by omega)
      intro j
      exact (by rw [hz.first,← hi]; exact ha i : 0 < z 0).trans_le
        (hz.strict.monotone (Nat.zero_le _))
    · intro i j
      exact hz.strict.lt_iff_lt.trans (hrank i j)
    · intro i hbot
      have hlt : (rank i).val < 2 := by
        by_contra hfalse
        obtain ⟨u,hu⟩ := hy_all 0 (by omega)
        obtain ⟨v,hv⟩ := hy_all 1 (by omega)
        have huv : α u < α v := by rw [hu,hv]; exact hy (by decide) (by omega)
        have hvi : α v < α i := by
          rw [hv,← hy_rank i]
          exact hy (by omega) (rank i).isLt
        exact hbot u v huv hvi
      have he : (rank i).val = 0 ∨ (rank i).val = 1 := by omega
      rcases he with hi | hi
      · rw [hi,hz.first,← hy_rank i,hi]
      · rw [hi,hz.second,← hy_rank i,hi]
    · intro i
      simpa only [hy_rank] using hz.move (rank i).val (rank i).isLt
    · intro i j k hij hjk
      exact hz.gap _ _ _ ((hrank i j).mpr hij) ((hrank j k).mpr hjk) (rank k).isLt
    · intro hq i
      apply hz.rational _ (rank i).val
      intro k hk
      obtain ⟨j,hj⟩ := hy_all k hk
      rw [← hj]
      exact hq j
  · refine ⟨α,ha,fun _ _ => Iff.rfl,fun _ _ => rfl,?_,?_,id⟩
    · intro i
      cases τ <;> simp [compatibleEntry]
    · intro i j k hij hjk
      have hij' := (hrank i j).mpr hij
      have hjk' := (hrank j k).mpr hjk
      have hk := (rank k).isLt
      omega

end Kodd
