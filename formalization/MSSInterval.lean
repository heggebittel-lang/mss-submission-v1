import MSSBlocks
import Mathlib.Topology.Order.IntermediateValue
namespace MSS.Interval
open PL Set Utility
variable {ι E : Type} [DecidableEq ι] [Fintype ι]

structure Survey (ι E : Type) where
  pay : E → ι
  gift : E → Finset ι
  lo : E → ℝ
  hi : E → ℝ
  legal : ∀ e, (gift e).Nonempty ∧ pay e ∉ gift e ∧ 0 < lo e ∧ lo e ≤ hi e
  grid : ι → List ℝ
  nodes : ∀ j t, t ∈ grid j ↔ ∃ e, pay e = j ∧ (t = lo e ∨ t = hi e)
  sorted : ∀ j (y : ℝ → ℝ), Times 0 ((grid j).map (fun t => (t,y t)))

variable (D : Survey ι E) (γ : ℝ) (σ : ι → ℝ)

def System :=
  ∃ (W : Finset ι → ℝ) (Y : ι → ℝ → ℝ), Gain γ W ∧ W Finset.univ = 1 ∧
    (∀ j, Y j (0:ℝ) = (0:ℝ) ∧ Test (σ j) ((D.grid j).map (fun t => (t,Y j t)))) ∧
    ∀ e, Y (D.pay e) (D.lo e) ≤ W (D.gift e) ∧ W (D.gift e) ≤ Y (D.pay e) (D.hi e)

def Feasible :=
  ∃ (W : Finset ι → ℝ) (L : ι → ℝ → ℝ) (u : (ι → ℝ) → ℝ) (a : E → ℝ),
    Gain γ W ∧ (∀ j, Loss (L j) ∧ ConvexOn ℝ (Ici 0) (fun t => σ j * L j t)) ∧
    Continuous u ∧ StrictMono u ∧ u 0 = 0 ∧
    (∀ S j, j ∉ S → ∀ t : ℝ, 0 ≤ t → u (trade S j t) = W S - L j t) ∧
    (∀ e, a e ∈ Icc (D.lo e) (D.hi e) ∧ u (trade (D.gift e) (D.pay e) (a e)) = 0) ∧
    ∀ e f, D.pay e = D.pay f → D.gift e = D.gift f → a e = a f

theorem realize (h : System D γ σ) : Feasible D γ σ := by
  obtain ⟨W,Y,g,_,m,k⟩ := h
  choose L l v c using fun j => construct (m j).2
  have hit (j t) (e : t ∈ D.grid j) : L j t = Y j t :=
    v j (t,Y j t) (List.mem_map.mpr ⟨t,e,rfl⟩)
  have one (e) : ∃ t ∈ Icc (D.lo e) (D.hi e), L (D.pay e) t = W (D.gift e) := by
    obtain ⟨_,_,p,b⟩ := D.legal e
    have ct := (l (D.pay e)).1.mono (show Icc (D.lo e) (D.hi e) ⊆ Ici 0 from
      fun _ ht => p.le.trans ht.1)
    apply intermediate_value_Icc b ct
    rw [hit _ _ ((D.nodes _ _).mpr ⟨e,rfl,Or.inl rfl⟩),
        hit _ _ ((D.nodes _ _).mpr ⟨e,rfl,Or.inr rfl⟩)]
    exact k e
  choose a b x using one
  obtain ⟨u,ct,s,z,t⟩ := implementation (W := W) (L := L)
    (fun i S hi => sub_pos.mp (g.pos i S hi)) g.zero
    (fun j => (l j).2.2.1) (fun j => (l j).1) (fun j => (l j).2.1)
  have p (e) := (D.legal e).2.2.1.le.trans (b e).1
  refine ⟨W,L,u,a,g,fun j => ⟨l j,c j⟩,ct,s,z,t,fun e => ⟨b e,?_⟩,?_⟩
  · rw [t _ _ (D.legal e).2.1 _ (p e),x,sub_self]
  intro e f ij st
  apply (l (D.pay e)).2.1.injOn (p e) (p f)
  rw [x,ij,st,x]

omit [Fintype ι] in
theorem rescale {W : Finset ι → ℝ} (g : Gain γ W) {r : ℝ} (hr : 0 < r) :
    Gain γ (fun S => r * W S) := by
  have m (i S) : Marg (fun T => r * W T) i S = r * Marg W i S := by simp [Marg,mul_sub]
  constructor
  · simp [g.zero]
  · intro i S n; rw [m]; exact mul_pos hr (g.pos i S n)
  · intro i S T st n; rw [m,m]; exact mul_le_mul_of_nonneg_left (g.sub i S T st n) hr.le
  intro i S n
  rw [m,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (g.floor i S n) hr.le

theorem scaleLoss {L : ℝ → ℝ} (h : Loss L) {r : ℝ} (hr : 0 < r) :
    Loss (fun t => r * L t) := by
  refine ⟨continuousOn_const.mul h.1,fun _ ha _ hb e =>
    mul_lt_mul_of_pos_left (h.2.1 ha hb e) hr,by simp [h.2.2.1],?_⟩
  intro M
  obtain ⟨t,p,k⟩ := h.2.2.2 (M/r)
  exact ⟨t,p,by change M < r * L t; rw [mul_comm]; exact (div_lt_iff₀ hr).mp k⟩

theorem endpoint_iff [Nonempty ι] : System D γ σ ↔ Feasible D γ σ := by
  refine ⟨realize D γ σ,?_⟩
  rintro ⟨W,L,u,a,g,c,_,_,_,t,h,_⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have pos : 0 < W {i} := by simpa [Marg,g.zero] using g.pos i ∅ (by simp)
  have pn := pos.trans_le (Adjust.mono g (Finset.subset_univ _))
  let r := (W Finset.univ)⁻¹
  have pr : 0 < r := inv_pos.mpr pn
  let Y := fun j s => r * L j s
  refine ⟨_,Y,rescale γ g pr,inv_mul_cancel₀ pn.ne',?_,?_⟩
  · intro j
    have m := scaleLoss (c j).1 pr
    refine ⟨m.2.2.1,(finite_test (D.sorted j (Y j)) _).mpr ⟨Y j,m,?_,?_⟩⟩
    · intro p hp
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hp
      rfl
    have e : (fun s => σ j * Y j s) = r • (fun s => σ j * L j s) := by
      funext s; exact mul_left_comm _ _ _
    rw [e]
    exact (c j).2.smul pr.le
  intro e
  obtain ⟨_,n,p,q⟩ := D.legal e
  obtain ⟨⟨b,d⟩,k⟩ := h e
  have pa := p.le.trans b
  rw [t _ _ n _ pa] at k
  rw [sub_eq_zero.mp k]
  have m := (c (D.pay e)).1.2.1.monotoneOn
  exact ⟨mul_le_mul_of_nonneg_left (m p.le pa b) pr.le,
    mul_le_mul_of_nonneg_left (m pa (p.le.trans q) d) pr.le⟩
theorem downward {δ : ℝ} (l : δ ≤ γ) (h : System D γ σ) : System D δ σ := by
  obtain ⟨W,Y,g,n,m,b⟩ := h
  refine ⟨W,Y,⟨g.zero,g.pos,g.sub,?_⟩,n,m,b⟩
  intro i T ht
  have pos : 0 < W {i} := by simpa [Marg,g.zero] using g.pos i ∅ (by simp)
  exact (mul_le_mul_of_nonneg_right l pos.le).trans (g.floor i T ht)

theorem independent [Nonempty ι] :
    (∃ τ : ι → ℝ, (∀ i, τ i = 1 ∨ τ i = -1) ∧ System D γ τ) ↔
    (∃ τ : ι → ℝ, (∀ i, τ i = 1 ∨ τ i = -1) ∧ Feasible D γ τ) := by
  simp_rw [endpoint_iff]
end MSS.Interval
#check MSS.Interval.realize
#print axioms MSS.Interval.realize
#check MSS.Interval.rescale
#print axioms MSS.Interval.rescale
#check MSS.Interval.scaleLoss
#print axioms MSS.Interval.scaleLoss
#check MSS.Interval.endpoint_iff
#print axioms MSS.Interval.endpoint_iff
#check MSS.Interval.downward
#print axioms MSS.Interval.downward
#check MSS.Interval.independent
#print axioms MSS.Interval.independent
