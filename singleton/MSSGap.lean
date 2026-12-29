import MSSBridge
namespace MSS.Singleton
open Kodd Kodd.OrderedReport
variable {n q d : ℕ} {ι : Type} [Fintype ι]

def policy (b : Bool) (τ : Ori) := b = true ∨ τ = .plus

theorem convertOrders (b : Bool) (S : Support n ι) (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (E : Finset (CompensationArc n)) (v : CompensationArc n → ℝ) (hv : ∀ x ∈ E, 0 < v x)
    (im : ∀ x, x ∈ E ↔ ∃ i, S.arc i = x) (eq : ∀ i, v (S.arc i) = a i) (k : ℕ) :
    k ∈ localOrders E v hv (policy b) ↔ admissible b (S.normalize a ha) k := by
  have h (τ : Ori) : singletonFeasible E v hv τ k ↔ (S.normalize a ha).FixedFits τ k :=
    exists_congr fun α => (sameFit S a ha E v hv im eq τ k α).symm
  change (∃ τ, policy b τ ∧ singletonFeasible E v hv τ k) ↔ _
  cases b
  · simp [policy,h,admissible]
  · simp only [policy,true_or,true_and,h,admissible,if_true,commonFits_iff]
    constructor
    · rintro ⟨τ,p⟩
      cases τ
      · exact Or.inl p
      · exact Or.inr p
    · rintro (p|p)
      · exact ⟨.plus,p⟩
      · exact ⟨.minus,p⟩

def dropAt (b : Bool) (E : Finset (CompensationArc n)) (v : CompensationArc n → ℝ)
    (hv : ∀ x ∈ E, 0 < v x) (d : ℕ) : Prop :=
  ∃ k l, IsLeast (localOrders E v hv (policy b)) k ∧
    IsLeast (fullOrders E v (policy b)) l ∧ k-l = d

def drops (n q : ℕ) (b : Bool) : Set ℕ :=
  {d | ∃ (E : Finset (CompensationArc n)) (v : CompensationArc n → ℝ)
    (hv : ∀ x ∈ E, 0 < v x), E.card ≤ q ∧ dropAt b E v hv d}

def bound (n q : ℕ) (b : Bool) := min (n-3) (if b then (2*q+1)/3-3 else 2*q/3-2)

theorem upper (b : Bool) (m : d ∈ drops n q b) : d ≤ bound n q b := by
  obtain ⟨E,v,hv,c,k,l,h,j,rfl⟩ := m
  have el := j.unique (completion h)
  subst l
  by_cases z : k ≤ 1
  · rw [min_eq_left z,Nat.sub_self]; exact Nat.zero_le _
  let S : Support n E := ⟨⟨Subtype.val,Subtype.val_injective⟩⟩
  let a : E → ℝ := fun i => v i
  have ha : ∀ i, 0 < a i := fun i => hv i i.property
  have im (x) : x ∈ E ↔ ∃ i, S.arc i = x :=
    ⟨fun f => ⟨⟨x,f⟩,rfl⟩,by rintro ⟨i,rfl⟩; exact i.property⟩
  have e := convertOrders b S a ha E v hv im (fun _ => rfl)
  have sep : separates b (S.normalize a ha) (k-1) := by
    constructor
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
      exact (e _).mp h.1
    · intro r
      have x : k ≤ k-1 := h.2 ((e _).mpr r)
      omega
  obtain ⟨u,w⟩ := lower b _ sep
  rw [Support.queryCount,Fintype.card_coe] at w
  cases b <;> simp [bound,price] at * <;> omega

theorem sharpOpen (b : Bool) (hd : 0 < d) (h : d ≤ bound n q b) :
    ∃ (ι : Type) (_ : Fintype ι) (S : Support n ι) (U : Set (ι → ℝ))
      (E : Finset (CompensationArc n)), IsOpen U ∧ U.Nonempty ∧ E.card ≤ q ∧
      (∀ x, x ∈ E ↔ ∃ i, S.arc i = x) ∧
      ∀ a ∈ U, ∃ (v : CompensationArc n → ℝ) (hv : ∀ x ∈ E, 0 < v x),
        (∀ i, v (S.arc i) = a i) ∧ dropAt b E v hv d := by
  classical
  have hn : d+3 ≤ n := by unfold bound at h; omega
  have hq : price b d ≤ q := by cases b <;> simp [bound,price] at * <;> omega
  obtain ⟨I,ft,S,U,o,ne,r⟩ := openReports b hn
  let E := Finset.univ.image S.arc
  have im (x) : x ∈ E ↔ ∃ i, S.arc i = x := by simp [E]
  refine ⟨I,ft,S,U,E,o,ne,?_,im,?_⟩
  · obtain ⟨a,f⟩ := ne
    obtain ⟨p,c,_⟩ := r a f
    rw [Support.queryCount] at c
    exact Finset.card_image_le.trans (by rw [Finset.card_univ,c]; exact hq)
  · intro a ha
    obtain ⟨p,_,hi,lo⟩ := r a ha
    let v := Function.extend S.arc a (fun _ => 1)
    have eq (i) : v (S.arc i) = a i := S.arc.injective.extend_apply a _ i
    have hv : ∀ x ∈ E, 0 < v x := by
      intro x hx
      obtain ⟨i,rfl⟩ := (im x).mp hx
      rw [eq]; exact p i
    have e := convertOrders b S a p E v hv im eq
    have j : IsLeast (localOrders E v hv (policy b)) (d+1) := by
      refine ⟨(e _).mpr hi,?_⟩
      rintro k ⟨τ,y,α,m⟩
      by_contra! l
      exact lo ((e d).mp ⟨τ,y,α,m.1,fun st hs => reversal_mono (by omega) (m.2 st hs)⟩)
    exact ⟨v,hv,eq,_,_,j,completion j,by omega⟩

theorem gapMaximum (n q : ℕ) (b : Bool) : IsGreatest (drops n q b) (bound n q b) := by
  refine ⟨?_,fun _ h => upper b h⟩
  by_cases z : bound n q b = 0
  · rw [z]
    let v := fun _ : CompensationArc n => (1:ℝ)
    have hv : ∀ x ∈ (∅ : Finset (CompensationArc n)), 0 < v x := by simp
    have j : IsLeast (localOrders ∅ v hv (policy b)) 0 :=
      ⟨⟨.plus,Or.inr rfl,fun _ => 1,singleton_linear_zero hv _ (fun _ => 1)
        (fun _ => zero_lt_one) (fun _ => zero_lt_one) (by simp) (by simp [compatibleEntry])⟩,
        fun _ _ => Nat.zero_le _⟩
    exact ⟨∅,v,hv,by simp,_,_,j,completion j,rfl⟩
  obtain ⟨_,_,_,_,E,_,⟨a,h⟩,c,_,r⟩ := sharpOpen b (Nat.pos_of_ne_zero z) le_rfl
  obtain ⟨v,hv,_,d⟩ := r a h
  exact ⟨E,v,hv,c,d⟩
end MSS.Singleton
#check MSS.Singleton.sharpOpen
#print axioms MSS.Singleton.sharpOpen
#check MSS.Singleton.gapMaximum
#print axioms MSS.Singleton.gapMaximum
