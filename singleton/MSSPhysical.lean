import MSSGap
import MSSRoute

/-! The local budget and open design directly on physical ordered pairs.
A point of the open box assigns one real threshold per observed pair. -/
namespace MSS.Singleton
open Kodd Kodd.OrderedReport Kodd.OpenDesign
noncomputable section
variable {n K : ℕ} {ι : Type} [Fintype ι]

def readThreshold (E : Finset (CompensationArc n)) (a : E → ℝ) (x : CompensationArc n) :=
  if h : x ∈ E then a ⟨x,h⟩ else 1

@[simp] theorem read_observed (E : Finset (CompensationArc n)) (a : E → ℝ) (e : E) :
    readThreshold E a e = a e := by simp [readThreshold,e.property]

def physicalCosts (n K : ℕ) (b : Bool) : Set ℕ :=
  {q | ∃ (E : Finset (CompensationArc n)) (a : CompensationArc n → ℝ)
    (ha : ∀ e ∈ E, 0 < a e), E.card = q ∧
    K+1 ∈ localOrders E a ha (policy b) ∧ K ∉ localOrders E a ha (policy b)}

theorem physicalLower {q : ℕ} {b : Bool} (h : q ∈ physicalCosts n K b) :
    K+3 ≤ n ∧ price b K ≤ q := by
  obtain ⟨E,v,hv,rfl,u,w⟩ := h
  let S : Support n E := ⟨⟨Subtype.val,Subtype.val_injective⟩⟩
  let a : E → ℝ := fun e => v e
  have ha : ∀ i, 0 < a i := fun i => hv i i.property
  have im (x) : x ∈ E ↔ ∃ i, S.arc i = x :=
    ⟨fun f => ⟨⟨x,f⟩,rfl⟩,by rintro ⟨i,rfl⟩; exact i.property⟩
  have e := convertOrders b S a ha E v hv im (fun _ => rfl)
  have sep : separates b (S.normalize a ha) K :=
    ⟨(e _).mp u,fun r => w ((e K).mpr r)⟩
  have a1 : K+3 ≤ n := by
    by_contra! z
    cases b
    · exact sep.2 (no_fixed_separator_low_dimension K (by omega) (S.normalize a ha) .plus sep.1)
    exact sep.2 (no_common_separator_low_dimension K (by omega) (S.normalize a ha) sep.1)
  have a2 : price b K ≤ (S.normalize a ha).queryCount := by
    cases b
    · exact fixed_lower _ .plus _ sep.1 sep.2
    exact pathLower _ sep
  rw [Support.queryCount,Fintype.card_coe] at a2
  exact ⟨a1,a2⟩

theorem physicalFixedLower (E : Finset (CompensationArc n)) (v : CompensationArc n → ℝ)
    (hv : ∀ x ∈ E, 0 < v x) (τ : Ori) (h : singletonFeasible E v hv τ (K+1))
    (l : ¬ singletonFeasible E v hv τ K) : K+3 ≤ n ∧ fixedBudget K ≤ E.card := by
  let S : Support n E := ⟨⟨Subtype.val,Subtype.val_injective⟩⟩
  let a : E → ℝ := fun e => v e
  have ha : ∀ i, 0 < a i := fun i => hv i i.property
  have im (x) : x ∈ E ↔ ∃ i, S.arc i = x :=
    ⟨fun f => ⟨⟨x,f⟩,rfl⟩,by rintro ⟨i,rfl⟩; exact i.property⟩
  have e (k : ℕ) : singletonFeasible E v hv τ k ↔ (S.normalize a ha).FixedFits τ k :=
    exists_congr fun x => (sameFit S a ha E v hv im (fun _ => rfl) τ k x).symm
  have hh := (e _).mp h
  have ll := mt (e K).mpr l
  have c := fixed_lower _ τ K hh ll
  rw [Support.queryCount,Fintype.card_coe] at c
  exact ⟨by by_contra! z; exact ll (no_fixed_separator_low_dimension K (by omega)
    (S.normalize a ha) τ hh),c⟩

def BoxOn (b : Bool) (K : ℕ) (E : Finset (CompensationArc n)) :=
  ∃ (l u : E → ℝ) (α : Row n ℝ),
    IsOpen (thresholdBox l u) ∧ (thresholdBox l u).Nonempty ∧ (∀ i, 0 < α i) ∧
    ∀ a ∈ thresholdBox l u, ∃ ha : ∀ e ∈ E, 0 < readThreshold E a e,
      fixedAt (singletonData E (readThreshold E a) ha) .plus (K+1) α ∧
      IsLeast (localOrders E (readThreshold E a) ha (policy b)) (K+1) ∧
      IsLeast (fullOrders E (readThreshold E a) (policy b)) 1

theorem transportBox (b : Bool) (S : Support n ι) (l u : ι → ℝ) (α : Row n ℝ)
    (ne : (thresholdBox l u).Nonempty) (p : ∀ i, 0 < α i)
    (h : ∀ a ∈ thresholdBox l u, ∃ ha : ∀ i, 0 < a i,
      (S.normalize a ha).queryCount = price b K ∧
      fixedAt (S.normalize a ha).toData .plus (K+1) α ∧
      ¬ admissible b (S.normalize a ha) K) :
    ∃ E : Finset (CompensationArc n), E.card = price b K ∧ BoxOn b K E := by
  classical
  let E := Finset.univ.image S.arc
  have im (x) : x ∈ E ↔ ∃ i, S.arc i = x := by simp [E]
  let f : ι → E := fun i => ⟨S.arc i,(im _).mpr ⟨i,rfl⟩⟩
  have onto : Function.Surjective f := by
    rintro ⟨e,m⟩
    obtain ⟨i,rfl⟩ := (im _).mp m
    exact ⟨i,rfl⟩
  let e := Equiv.ofBijective f (show Function.Bijective f from
    ⟨fun _ _ r => S.arc.injective (congrArg Subtype.val r),onto⟩)
  obtain ⟨a,ha⟩ := ne
  obtain ⟨_,c,_⟩ := h a ha
  rw [Support.queryCount] at c
  let L := l ∘ e.symm
  let U := u ∘ e.symm
  refine ⟨E,?_,L,U,α,thresholdBox_open _ _,⟨a ∘ e.symm,fun i => ha _⟩,p,?_⟩
  · rw [← Fintype.card_coe,← Fintype.card_congr e]
    exact c
  intro x hx
  have pos : x ∘ e ∈ thresholdBox l u := by
    intro i
    simpa [L,U] using hx (e i)
  obtain ⟨q,_,g,z⟩ := h _ pos
  let v := readThreshold E x
  have eq (i) : v (S.arc i) = (x ∘ e) i := read_observed E x (e i)
  have hv : ∀ y ∈ E, 0 < v y := by
    intro y m
    obtain ⟨i,rfl⟩ := (im y).mp m
    exact (eq i).symm ▸ q i
  have fit := (sameFit S _ q E v hv im eq .plus _ α).mp g
  have least : IsLeast (localOrders E v hv (policy b)) (K+1) := by
    refine ⟨⟨.plus,.inr rfl,α,fit⟩,?_⟩
    rintro k ⟨s,y,β,m⟩
    by_contra! small
    exact z ((convertOrders b S _ q E v hv im eq K).mp
      ⟨s,y,β,m.1,fun st hs => reversal_mono (by omega) (m.2 st hs)⟩)
  exact ⟨hv,fit,least,by simpa using completion least⟩

theorem physicalBox (b : Bool) (hn : K+3 ≤ n) :
    ∃ E : Finset (CompensationArc n), E.card = price b K ∧ BoxOn b K E := by
  cases b
  · obtain ⟨l,u,α,_,ne,p,h⟩ := fixed_open_attainment hn
    refine transportBox false (optSupport hn (by decide : 0 ≤ 1)) l u α ne p ?_
    intro a m
    obtain ⟨ha,v,w⟩ := h a m
    exact ⟨ha,opt_queryCount hn _ ha,v,w⟩
  let m := K+2
  let q := outsideCount m+1
  have hm : 2 ≤ m := by omega
  have hm1 : m-1 = K+1 := by omega
  have hm2 : m-2 = K := by omega
  obtain ⟨scale,hscale,hmarg⟩ := open_scale (m/2) (by omega)
  refine transportBox true (optSupport hn (by decide : 1 ≤ 1))
    (Kodd.OpenDesign.lower m q) (Kodd.OpenDesign.upper m q scale) (witnessGain n scale)
    (box_nonempty hm le_rfl hscale hmarg) (witnessGain_pos hscale) ?_
  intro a ha
  refine ⟨box_positive ha,opt_queryCount hn _ (box_positive ha),?_,?_⟩
  · unfold optSupport
    simpa only [hm1] using box_uniform_high hm hn le_rfl ha hscale
  · simp only [admissible,if_true,commonFits_iff]
    have hp := box_no_low_positive hm hn le_rfl ha (Nat.le_succ (outsideCount m))
    rw [hm2] at hp
    exact fun h => h.elim hp (box_no_minus_with_return hm hn le_rfl ha rfl hscale K)

def openCosts (n K : ℕ) (b : Bool) : Set ℕ :=
  {q | ∃ E : Finset (CompensationArc n), E.card = q ∧ BoxOn b K E}

theorem open_subset (n K : ℕ) (b : Bool) : openCosts n K b ⊆ physicalCosts n K b := by
  rintro q ⟨E,c,l,u,α,_,⟨a,m⟩,_,h⟩
  obtain ⟨ha,_,w,_⟩ := h a m
  exact ⟨E,_,ha,c,w.1,fun v => by have := w.2 v; omega⟩

theorem physicalMinimum (b : Bool) (hn : K+3 ≤ n) :
    IsLeast (physicalCosts n K b) (price b K) ∧ IsLeast (openCosts n K b) (price b K) := by
  have h : price b K ∈ openCosts n K b := physicalBox b hn
  exact ⟨⟨open_subset _ _ _ h,fun _ u => (physicalLower u).2⟩,
    ⟨h,fun _ u => (physicalLower (open_subset _ _ _ u)).2⟩⟩

theorem physicalEmpty (b : Bool) (hn : n ≤ K+2) :
    physicalCosts n K b = ∅ ∧ openCosts n K b = ∅ := by
  have f : physicalCosts n K b = ∅ := Set.eq_empty_of_forall_notMem
    fun _ h => by have := (physicalLower h).1; omega
  exact ⟨f,Set.eq_empty_of_subset_empty (f ▸ open_subset n K b)⟩

end
end MSS.Singleton
#check MSS.Singleton.physicalLower
#print axioms MSS.Singleton.physicalLower
#check MSS.Singleton.physicalFixedLower
#print axioms MSS.Singleton.physicalFixedLower
#print MSS.Singleton.BoxOn
#check MSS.Singleton.physicalBox
#print axioms MSS.Singleton.physicalBox
#check MSS.Singleton.physicalMinimum
#print axioms MSS.Singleton.physicalMinimum
#check MSS.Singleton.physicalEmpty
#print axioms MSS.Singleton.physicalEmpty
