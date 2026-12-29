import Kodd.OrderedSupportGrid

set_option autoImplicit false

namespace Kodd.OpenDesign

open OrderedReport

abbrev Slot (m q : ℕ) := Fin m ⊕ Fin q
def outsideCount (m : ℕ) : ℕ := (m+1)/2

/-- Endpoint, chain, odd terminal, and (if included) return slots, in that
    order. The return for three focal knots is the reciprocal at good 3. -/
def outsidePair (m e : ℕ) : ℕ × ℕ :=
  if e = 0 then (1,2*(m/2))
  else if e < m/2 then (2*e+1,2*e)
  else if e = m/2 ∧ m%2 = 1 then (m,2*(m/2)-1)
  else if m = 3 then (1,3) else (2,1)

theorem outside_bounds {m e : ℕ} (hm : 2 ≤ m) (_he : e < outsideCount m+1) :
    let p := outsidePair m e
    0 < p.1 ∧ p.1 ≤ m ∧ 0 < p.2 ∧ p.2 ≤ m ∧ p.1 ≠ p.2 := by
  dsimp only [outsidePair]
  split_ifs <;> simp only <;> omega

theorem outside_targets_injective {m e f : ℕ} (hm : 2 ≤ m)
    (he : e < outsideCount m+1) (hf : f < outsideCount m+1)
    (h : (outsidePair m e).2 = (outsidePair m f).2) : e = f := by
  unfold outsideCount at he hf
  unfold outsidePair at h
  split_ifs at h <;> simp only at h <;> omega

theorem outsidePair_head {m : ℕ} : outsidePair m 0 = (1,2*(m/2)) := by
  simp [outsidePair]

theorem outsidePair_chain {m u : ℕ} (hu : 1 ≤ u) (huh : u < m/2) :
    outsidePair m u = (2*u+1,2*u) := by simp [outsidePair,show u ≠ 0 by omega,huh]

theorem outsidePair_terminal {m : ℕ} (hm : 2 ≤ m) (ho : m%2 = 1) :
    outsidePair m (m/2) = (m,2*(m/2)-1) := by
  simp [outsidePair,show m/2 ≠ 0 by omega,ho]

theorem outsidePair_return {m : ℕ} (hm : 2 ≤ m) :
    outsidePair m (outsideCount m) = if m = 3 then (1,3) else (2,1) := by
  unfold outsideCount outsidePair
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]

def label (n : ℕ) (hn : 0 < n) (i : ℕ) : Fin n :=
  ⟨min i (n-1),by omega⟩

theorem label_val {n : ℕ} {hn : 0 < n} {i : ℕ} (hi : i < n) :
    (label n hn i).val = i := by
  exact min_eq_left (by omega)

theorem label_inj {n : ℕ} {hn : 0 < n} {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : label n hn i = label n hn j) : i = j := by
  simpa only [label_val hi,label_val hj] using congrArg Fin.val h

def focalGood {m n : ℕ} (hn : m+1 ≤ n) (i : ℕ) : Fin n :=
  label n (by omega) i

def endpoints {m n q : ℕ} (hn : m+1 ≤ n) : Slot m q → Fin n × Fin n
  | .inl i => (focalGood hn (i.val+1),focalGood hn 0)
  | .inr e => (focalGood hn (outsidePair m e.val).1,focalGood hn (outsidePair m e.val).2)

private theorem endpoints_loopless {m n q : ℕ} (hm : 2 ≤ m) (hn : m+1 ≤ n)
    (hq : q ≤ outsideCount m+1) (e : Slot m q) : (endpoints hn e).1 ≠ (endpoints hn e).2 := by
  cases e with
  | inl i =>
    intro h
    have he := label_inj (hn := by omega) (by have := i.isLt; omega) (by omega) h
    omega
  | inr e =>
    have hb := outside_bounds hm (e.isLt.trans_le hq)
    intro h
    exact hb.2.2.2.2 (label_inj (hn := by omega) (by omega) (by omega) h)

private theorem endpoints_injective {m n q : ℕ} (hm : 2 ≤ m) (hn : m+1 ≤ n)
    (hq : q ≤ outsideCount m+1) : Function.Injective (endpoints (q := q) hn) := by
  intro e f h
  cases e with
  | inl i =>
    cases f with
    | inl j =>
      apply congrArg Sum.inl
      apply Fin.ext
      have ht : i.val+1 = j.val+1 :=
        label_inj (hn := by omega) (by have := i.isLt; omega) (by have := j.isLt; omega)
          (congrArg Prod.fst h)
      omega
    | inr j =>
      have hb := outside_bounds hm (j.isLt.trans_le hq)
      have hf : 0 = (outsidePair m j.val).2 :=
        label_inj (hn := by omega) (by omega) (by omega) (congrArg Prod.snd h)
      omega
  | inr i =>
    have hb := outside_bounds hm (i.isLt.trans_le hq)
    cases f with
    | inl j =>
      have hf : (outsidePair m i.val).2 = 0 :=
        label_inj (hn := by omega) (by omega) (by omega) (congrArg Prod.snd h)
      omega
    | inr j =>
      have hb' := outside_bounds hm (j.isLt.trans_le hq)
      apply congrArg Sum.inr
      apply Fin.ext
      exact outside_targets_injective hm (i.isLt.trans_le hq) (j.isLt.trans_le hq)
        (label_inj (hn := by omega) (by omega) (by omega) (congrArg Prod.snd h))

def support {m n q : ℕ} (hm : 2 ≤ m) (hn : m+1 ≤ n) (hq : q ≤ outsideCount m+1) :
    Support n (Slot m q) where
  arc :=
    ⟨fun e => ⟨endpoints hn e,endpoints_loopless hm hn hq e⟩,
      fun _ _ h => endpoints_injective hm hn hq (congrArg Subtype.val h)⟩

variable {m n q : ℕ} (hm : 2 ≤ m) (hn : m+1 ≤ n) (hq : q ≤ outsideCount m+1)

@[simp] theorem support_focal_source (i : Fin m) :
    (support hm hn hq).source (.inl i) = focalGood hn (i.val+1) := rfl

@[simp] theorem support_focal_target (i : Fin m) :
    (support hm hn hq).target (.inl i) = focalGood hn 0 := rfl

@[simp] theorem support_outside_source (e : Fin q) :
    (support hm hn hq).source (.inr e) = focalGood hn (outsidePair m e.val).1 := rfl

@[simp] theorem support_outside_target (e : Fin q) :
    (support hm hn hq).target (.inr e) = focalGood hn (outsidePair m e.val).2 := rfl

theorem outside_not_focal (e : Fin q) :
    (support hm hn hq).target (.inr e) ≠ focalGood hn 0 := by
  have hb := outside_bounds hm (e.isLt.trans_le hq)
  intro h
  have hz : (outsidePair m e.val).2 = 0 := label_inj (hn := by omega) (by omega) (by omega) h
  omega

theorem outside_target_inj :
    Function.Injective (fun e : Fin q => (support hm hn hq).target (.inr e)) := by
  intro e f h
  have hb := outside_bounds hm (e.isLt.trans_le hq)
  have hb' := outside_bounds hm (f.isLt.trans_le hq)
  exact Fin.ext (outside_targets_injective hm (e.isLt.trans_le hq) (f.isLt.trans_le hq)
    (label_inj (hn := by omega) (by omega) (by omega) h))

noncomputable def starSlots (j : Fin n) : List (Slot m q) := by
  classical
  exact if j = focalGood hn 0 then (List.finRange m).map Sum.inl
    else if h : ∃ e : Fin q, (support hm hn hq).target (.inr e) = j then [.inr h.choose] else []

@[simp] theorem starSlots_focal :
    starSlots hm hn hq (focalGood hn 0) = (List.finRange m).map Sum.inl := by
  simp [starSlots]

@[simp] theorem starSlots_outside (e : Fin q) :
    starSlots hm hn hq ((support hm hn hq).target (.inr e)) = [.inr e] := by
  classical
  let j := (support hm hn hq).target (.inr e)
  have he : ∃ f : Fin q, (support hm hn hq).target (.inr f) = j := ⟨e,rfl⟩
  rw [starSlots,if_neg (outside_not_focal hm hn hq e),dif_pos he]
  rw [outside_target_inj hm hn hq he.choose_spec]

theorem starSlots_cover (j : Fin n) (e : Slot m q) :
    e ∈ starSlots hm hn hq j ↔ (support hm hn hq).target e = j := by
  classical
  by_cases h : j = focalGood hn 0
  · subst j
    cases e with
    | inl i => simp [starSlots_focal]
    | inr f => simp only [starSlots_focal,List.mem_map,reduceCtorEq,and_false,exists_false,
        outside_not_focal]
  · by_cases he : ∃ f : Fin q, (support hm hn hq).target (.inr f) = j
    · obtain ⟨f,rfl⟩ := he
      rw [starSlots_outside,List.mem_singleton]
      cases e with
      | inl i =>
        have hne := outside_not_focal hm hn hq f
        change Sum.inl i = Sum.inr f ↔ focalGood hn 0 = (support hm hn hq).target (.inr f)
        constructor
        · intro h
          cases h
        · exact fun h => (hne h.symm).elim
      | inr e => exact ⟨fun h => congrArg (support hm hn hq).target h,
          fun h => congrArg Sum.inr (outside_target_inj hm hn hq h)⟩
    · rw [starSlots,if_neg h,dif_neg he]
      cases e with
      | inl i => exact ⟨by simp,fun heq => (h heq.symm).elim⟩
      | inr e => exact ⟨by simp,fun h => (he ⟨e,h⟩).elim⟩

end Kodd.OpenDesign
