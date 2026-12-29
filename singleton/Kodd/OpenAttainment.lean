import Kodd.OpenDesignFit

set_option autoImplicit false

namespace Kodd.OpenDesign

open OrderedReport

/-- (m+\lceil m/2\rceil) with (m=K+2). -/
def budget (K : ℕ) : ℕ := K+2+(K+3)/2

/-- Every report in the given set is separated, with the same positive
    high-order witness throughout. -/
def UniformFixed {n : ℕ} {ι : Type*} [Fintype ι] (S : Support n ι) (K : ℕ)
    (U : Set (ι → ℝ)) (α : Row n ℝ) : Prop :=
  (∀ i, 0 < α i) ∧ ∀ a ∈ U, ∃ ha : ∀ e, 0 < a e,
    fixedAt (S.normalize a ha).toData .plus (K+1) α ∧ ¬(S.normalize a ha).FixedFits .plus K

def UniformCommon {n : ℕ} {ι : Type*} [Fintype ι] (S : Support n ι) (K : ℕ)
    (U : Set (ι → ℝ)) (α : Row n ℝ) : Prop :=
  (∀ i, 0 < α i) ∧ ∀ a ∈ U, ∃ ha : ∀ e, 0 < a e,
    commonAt (S.normalize a ha).toData (K+1) α ∧ ¬(S.normalize a ha).CommonFits K

abbrev OptSlots (K : ℕ) (extra : ℕ) := Slot (K+2) (outsideCount (K+2)+extra)

def optSupport {n K extra : ℕ} (hn : K+3 ≤ n) (he : extra ≤ 1) :
    Support n (OptSlots K extra) :=
  support (by omega) (by omega) (Nat.add_le_add_left he _)

theorem opt_queryCount {n K extra : ℕ} (hn : K+3 ≤ n) (he : extra ≤ 1)
    {a : OptSlots K extra → ℝ} (ha : ∀ e, 0 < a e) :
    ((optSupport hn he).normalize a ha).queryCount = budget K+extra := by
  rw [Support.queryCount,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  unfold budget outsideCount
  omega

/-- Corollary 3.2, fixed positive orientation. The coordinates are the
    physical thresholds on one support of size (B_K). -/
theorem fixed_open_attainment {n K : ℕ} (hn : K+3 ≤ n) :
    ∃ l u : OptSlots K 0 → ℝ, ∃ α : Row n ℝ,
      IsOpen (thresholdBox l u) ∧ (thresholdBox l u).Nonempty ∧
      UniformFixed (optSupport hn (by decide : 0 ≤ 1)) K (thresholdBox l u) α := by
  let m := K+2
  let q := outsideCount m+0
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hq : q ≤ outsideCount m+1 := by dsimp [q]; omega
  have hq' : outsideCount m ≤ q := by dsimp [q]; omega
  have hm1 : m-1 = K+1 := by omega
  have hm2 : m-2 = K := by omega
  obtain ⟨scale,hscale,hmarg⟩ := open_scale (m/2) (by omega)
  refine ⟨lower m q,upper m q scale,witnessGain n scale,thresholdBox_open _ _,
    box_nonempty hm hq hscale hmarg,witnessGain_pos hscale,?_⟩
  intro a ha
  unfold optSupport
  refine ⟨box_positive ha,?_,?_⟩
  · simpa only [hm1] using box_uniform_high hm hn hq ha hscale
  · simpa only [hm2] using box_no_low_positive hm hn hq ha hq'

/-- Corollary 3.2, unknown common orientation. The common high witness
    uses plus, and the return query rules out minus for the entire box. -/
theorem common_open_attainment {n K : ℕ} (hn : K+3 ≤ n) :
    ∃ l u : OptSlots K 1 → ℝ, ∃ α : Row n ℝ,
      IsOpen (thresholdBox l u) ∧ (thresholdBox l u).Nonempty ∧
      UniformCommon (optSupport hn (by decide : 1 ≤ 1)) K (thresholdBox l u) α := by
  let m := K+2
  let q := outsideCount m+1
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hm1 : m-1 = K+1 := by omega
  have hm2 : m-2 = K := by omega
  obtain ⟨scale,hscale,hmarg⟩ := open_scale (m/2) (by omega)
  refine ⟨lower m q,upper m q scale,witnessGain n scale,thresholdBox_open _ _,
    box_nonempty hm le_rfl hscale hmarg,witnessGain_pos hscale,?_⟩
  intro a ha
  unfold optSupport
  refine ⟨box_positive ha,Or.inl ?_,?_⟩
  · simpa only [hm1] using box_uniform_high hm hn le_rfl ha hscale
  · rw [commonFits_iff]
    have hp := box_no_low_positive hm hn le_rfl ha (Nat.le_succ (outsideCount m))
    rw [hm2] at hp
    exact fun h => h.elim hp (box_no_minus_with_return hm hn le_rfl ha rfl hscale K)

/-- Low-dimensional emptiness holds at every threshold vector. -/
theorem no_fixed_separator_low_dimension {n : ℕ} {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F] (K : ℕ) (hn : n ≤ K+2)
    (D : Dataset n F) (τ : Ori) :
    D.FixedFits τ (K+1) → D.FixedFits τ K :=
  fun ⟨α,h⟩ => ⟨α,(low_dimension_fixedAt D τ K hn α).mp h⟩

theorem no_common_separator_low_dimension {n : ℕ} {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F] (K : ℕ) (hn : n ≤ K+2)
    (D : Dataset n F) :
    D.CommonFits (K+1) → D.CommonFits K :=
  fun ⟨α,h⟩ => ⟨α,(low_dimension_commonAt D K hn α).mp h⟩

end Kodd.OpenDesign
