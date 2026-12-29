import Kodd.OpenDesignBox

set_option autoImplicit false

namespace Kodd.OpenDesign

open OrderedReport

theorem increasing_ofFn_of_strictMono {m : ℕ} {f : Fin m → ℝ}
    (hp : ∀ i, 0 < f i) (hf : StrictMono f) : increasingFrom 0 (List.ofFn f) := by
  apply (increasingFrom_iff 0 _).mpr
  refine ⟨?_,List.pairwise_ofFn.mpr hf⟩
  intro b hb
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
  exact hp i

theorem strictMono_of_increasing_ofFn {m : ℕ} {f : Fin m → ℝ}
    (h : increasingFrom 0 (List.ofFn f)) : StrictMono f :=
  List.pairwise_ofFn.mp ((increasingFrom_iff 0 _).mp h).2

theorem starSlots_threshold_order {m n q : ℕ} (hm : 2 ≤ m) (hn : m+1 ≤ n)
    (hq : q ≤ outsideCount m+1) {scale : ℝ} {a : Slot m q → ℝ} (ha : a ∈ box m q scale) (j : Fin n) :
    increasingFrom 0 ((starSlots hm hn hq j).map a) := by
  classical
  by_cases hj : j = focalGood hn 0
  · subst j
    rw [starSlots_focal,List.map_map,← List.ofFn_eq_map]
    exact increasing_ofFn_of_strictMono (fun i => box_positive ha (.inl i)) (box_focal_strict ha)
  · by_cases he : ∃ e : Fin q, (support hm hn hq).target (.inr e) = j
    · obtain ⟨e,rfl⟩ := he
      rw [starSlots_outside]
      exact ⟨box_positive ha _,trivial⟩
    · rw [starSlots,if_neg hj,dif_neg he]
      trivial

noncomputable def thresholdAt {m q : ℕ} (a : Slot m q → ℝ) (i : ℕ) : ℝ :=
  if hi : 1 ≤ i ∧ i ≤ m then a (.inl ⟨i-1,by omega⟩) else 0

noncomputable def heightAt {m n : ℕ} (hn : m+1 ≤ n) (α : Row n ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else α (focalGood hn i)

theorem thresholdAt_at {m q : ℕ} (a : Slot m q → ℝ) (i : Fin m) :
    thresholdAt a (i.val+1) = a (.inl i) := by
  rw [thresholdAt,dif_pos (show 1 ≤ i.val+1 ∧ i.val+1 ≤ m by omega)]
  congr

theorem heightAt_at {m n : ℕ} (hn : m+1 ≤ n) (α : Row n ℝ) (i : Fin m) :
    heightAt hn α (i.val+1) = α (focalGood hn (i.val+1)) := by
  simp [heightAt]

theorem thresholdAt_delta {m q : ℕ} (a : Slot m q → ℝ) {i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    thresholdAt a i-thresholdAt a (i-1) = Restructured.focalGapSequence (fun j : Fin m => a (.inl j)) i := by
  have h : 1 ≤ i ∧ i ≤ m := ⟨hi,him⟩
  rw [Restructured.focalGapSequence,dif_pos h]
  by_cases h1 : i = 1
  · subst i
    simp [Restructured.focalGap,thresholdAt,him]
  · have hh : 1 ≤ i-1 ∧ i-1 ≤ m := by omega
    simp only [thresholdAt,dif_pos h,dif_pos hh,Restructured.focalGap,if_neg (show i-1 ≠ 0 by omega)]

private theorem pointSlopes_range (b x : ℕ → ℝ) (i r : ℕ) :
    pointSlopes (b i) (x i) ((List.range' (i+1) r).map fun j => (b j,x j)) =
      ((List.range' (i+1) r).map fun j => (x j-x (j-1))/(b j-b (j-1))) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [List.range'_succ]
    simp only [List.map_cons,pointSlopes,Nat.add_sub_cancel,ih]

private theorem differences_range (s : ℕ → ℝ) (i r : ℕ) :
    differences (s i) ((List.range' (i+1) r).map s) =
      ((List.range' (i+1) r).map fun j => s j-s (j-1)) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [List.range'_succ]
    simp only [List.map_cons,differences,Nat.add_sub_cancel,ih]

noncomputable def slopeAt {m n q : ℕ} (hn : m+1 ≤ n) (a : Slot m q → ℝ)
    (α : Row n ℝ) (i : ℕ) : ℝ :=
  (heightAt hn α i-heightAt hn α (i-1)) / Restructured.focalGapSequence (fun j : Fin m => a (.inl j)) i

theorem focal_differences {m n q : ℕ} (hm : 2 ≤ m) (hn : m+1 ≤ n)
    (hq : q ≤ outsideCount m+1) (a : Slot m q → ℝ) (α : Row n ℝ) :
    differences (α (focalGood hn 0)) (pointSlopes 0 0
        (((starSlots hm hn hq (focalGood hn 0)).map
          (fun e => (a e,α ((support hm hn hq).source e)))))) =
      (slopeAt hn a α 1-α (focalGood hn 0))::
        ((List.range' 2 (m-1)).map fun i => slopeAt hn a α i-slopeAt hn a α (i-1)) := by
  rw [starSlots_focal,List.map_map]
  change differences _ (pointSlopes _ _ ((List.finRange m).map
    (fun (i : Fin m) => (a (.inl i),α ((support hm hn hq).source (.inl i)))))) = _
  have he : ((List.finRange m).map (fun (i : Fin m) =>
      (a (.inl i),α ((support hm hn hq).source (.inl i))))) =
        (List.range' 1 m).map (fun j => (thresholdAt a j,heightAt hn α j)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      have hlt : i < m := by simpa using hi
      simp only [List.getElem_map,List.getElem_finRange,List.getElem_range'_1,
        Nat.add_comm 1 i,support_focal_source]
      rw [thresholdAt_at a (⟨i,hlt⟩ : Fin m),heightAt_at hn α (⟨i,hlt⟩ : Fin m)]
      rfl
  rw [he]
  have h0 : thresholdAt a 0 = 0 := by simp [thresholdAt]
  have hx0 : heightAt hn α 0 = 0 := by simp [heightAt]
  have hps := pointSlopes_range (thresholdAt a) (heightAt hn α) 0 m
  rw [h0,hx0,Nat.zero_add] at hps
  rw [hps]
  have hslopes : ((List.range' 1 m).map fun j =>
      (heightAt hn α j-heightAt hn α (j-1))/(thresholdAt a j-thresholdAt a (j-1))) =
      (List.range' 1 m).map (slopeAt hn a α) := by
    apply List.map_congr_left
    intro i hi
    have hs := List.mem_range'_1.mp hi
    rw [thresholdAt_delta a (by omega) (by omega)]
    rfl
  have hr : List.range' 1 m = 1::List.range' 2 (m-1) := by
    have h := List.range'_succ (s := 1) (n := m-1) (step := 1)
    rwa [show m-1+1 = m by omega] at h
  rw [hslopes,hr,List.map_cons,differences,differences_range]

theorem singleSlot_sign (τ : Ori) (K : ℕ) {b x z : ℝ} (hb : 0 < b) :
    reversalAtMost τ K (differences z (pointSlopes 0 0 [(b,x)])) ↔
      directionNonnegative τ (x-b*z) := by
  simp only [pointSlopes,differences,sub_zero]
  rw [saturated_cons τ K _ [] (by simp)]
  cases τ
  · exact Restructured.signed_secant_iff .plus hb
  · exact Restructured.signed_secant_iff .minus hb

theorem rescale_fixedAt {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} (D : Data n F) (τ : Ori) (K : ℕ) (α : Row n F)
    {c : F} (hc : 0 < c) (h : fixedAt D τ K α) :
    fixedAt D τ K (fun i => c*α i) := by
  obtain ⟨p,hp,hpos,ht,ho,hl,hrev⟩ := (fixed_matrix_representation D τ K α).mp h
  refine (fixed_matrix_representation D τ K _).mpr ⟨p,hp,fun i => mul_pos hc (hpos i),?_,?_,hl,?_⟩
  · intro r hr
    simp [rowEval_scale_assignment,ht r hr]
  · intro r hr
    rw [rowEval_scale_assignment]
    exact mul_pos hc (ho r hr)
  · intro r hr
    rw [rowEval_scale_assignment]
    exact mul_nonneg hc.le (hrev r hr)

end Kodd.OpenDesign
