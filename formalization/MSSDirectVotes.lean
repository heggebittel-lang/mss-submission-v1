import MSSRawThree
import Mathlib.Topology.Order.IntermediateValue

/-! Direct comparison of bundle values with the loss at each posted price.
The same loss and valuation determine all thresholds for repeated trades. -/

namespace MSS.Binary
open PL Three Set
noncomputable section

variable {ι : Type} {γ σ : ℝ} {s : Bool}

abbrev Shape := (ℝ → ℝ) → Prop
def anyLoss : Shape := fun _ => True
def either : Shape := fun L => ConvexOn ℝ (Ici 0) L ∨ ConcaveOn ℝ (Ici 0) L
def signed (σ : ℝ) : Shape := fun L => ConvexOn ℝ (Ici 0) (fun t => σ * L t)

def vote (s yes : Bool) (v c : ℝ) :=
  if yes then (if s then c < v else c ≤ v) else (if s then v < c else v ≤ c)

theorem threshold_exists {L : ℝ → ℝ} (l : Loss L) {v : ℝ} (p : 0 < v) :
    ∃! t, 0 < t ∧ L t = v := by
  obtain ⟨b,h,u⟩ := l.2.2.2 v
  have ct := l.1.mono (show Icc 0 b ⊆ Ici (0:ℝ) from fun _ a => a.1)
  obtain ⟨t,a,w⟩ := intermediate_value_Icc h.le ct
    (show v ∈ Icc (L 0) (L b) from ⟨l.2.2.1.symm ▸ p.le,u.le⟩)
  have z : 0 < t := by
    refine lt_of_le_of_ne a.1 ?_
    rintro rfl
    exact p.ne (l.2.2.1.symm.trans w)
  exact ⟨t,⟨z,w⟩,fun y g => l.2.1.injOn g.1.le z.le (g.2.trans w.symm)⟩

theorem threshold_vote {L : ℝ → ℝ} (l : Loss L) {p t v : ℝ}
    (hp : 0 < p) (ht : 0 < t) (eq : L t = v) (s y : Bool) :
    reply s y t p ↔ vote s y v (L p) := by
  subst v
  cases s <;> cases y <;> simp only [vote,reply,hp,true_and,if_true,
    Bool.false_eq_true,if_false,l.2.1.le_iff_le hp.le ht.le,l.2.1.le_iff_le ht.le hp.le,
    l.2.1.lt_iff_lt hp.le ht.le,l.2.1.lt_iff_lt ht.le hp.le]

variable [DecidableEq ι]

def Quoted (m : Menu ι) (s : Bool) (W : Finset ι → ℝ) (L : ι → ℝ → ℝ) :=
  ∀ q ∈ m, q.1.2.Nonempty ∧ q.1.1 ∉ q.1.2 ∧ 0 < q.2.1 ∧
    vote s q.2.2 (W q.1.2) (L q.1.1 q.2.1)

def Direct (m : Menu ι) (γ : ℝ) (s : Bool) (H : Shape) :=
  ∃ W L, Gain γ W ∧ (∀ j, Loss (L j) ∧ H (L j)) ∧ Quoted m s W L

def Model (D : Report ι) (γ : ℝ) (H : Shape) :=
  ∃ (W : Finset ι → ℝ) (L : ι → ℝ → ℝ), Gain γ W ∧
    (∀ j, Loss (L j) ∧ H (L j)) ∧ ∀ j S t, D.asks j S t → L j t = W S

variable {m : Menu ι} {D : Report ι} {H : Shape}

omit [DecidableEq ι] in
theorem record_votes {W : Finset ι → ℝ} {L : ι → ℝ → ℝ}
    (l : ∀ j, Loss (L j)) (fit : ∀ j S t, D.asks j S t → L j t = W S)
    (a : ∀ q ∈ m, records D s q) : Quoted m s W L := by
  intro q h
  obtain ⟨t,b,p⟩ := a q h
  obtain ⟨k,n,u⟩ := D.legal _ _ _ b
  exact ⟨k,n,p.1,(threshold_vote (l _) p.1 u (fit _ _ _ b) s q.2.2).mp p⟩

variable [Fintype ι]

theorem complete_votes {W : Finset ι → ℝ} {L : ι → ℝ → ℝ}
    (g : Gain γ W) (l : ∀ j, Loss (L j)) (a : Quoted m s W L) :
    ∃ R : Report ι, covered R m ∧ (∀ j S t, R.asks j S t → L j t = W S) ∧
      ∀ q ∈ m, records R s q := by
  let asks := fun j S t => (j,S) ∈ m.map Prod.fst ∧ S.Nonempty ∧ j ∉ S ∧ 0 < t ∧ L j t = W S
  have legal : ∀ j S t, asks j S t → S.Nonempty ∧ j ∉ S ∧ 0 < t :=
    fun _ _ _ h => ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩
  have unique : ∀ j S t u, asks j S t → asks j S u → t = u :=
    fun j _ _ _ p q => (l j).2.1.injOn p.2.2.2.1.le q.2.2.2.1.le
      (p.2.2.2.2.trans q.2.2.2.2.symm)
  refine ⟨ofAsks asks legal unique,fun _ _ _ h => h.1,fun _ _ _ h => h.2.2.2.2,?_⟩
  intro q h
  obtain ⟨e,n,p,b⟩ := a q h
  obtain ⟨i,hi⟩ := e
  have w : 0 < W {i} := by simpa [Marg,g.zero] using g.pos i ∅ (by simp)
  have v : 0 < W q.1.2 := w.trans_le
    (Space.incMono (fun j S hj => sub_pos.mp (g.pos j S hj)) (Finset.singleton_subset_iff.mpr hi))
  obtain ⟨t,⟨u,k⟩,_⟩ := threshold_exists (l q.1.1) v
  exact ⟨t,⟨List.mem_map.mpr ⟨q,h,rfl⟩,⟨i,hi⟩,n,u,k⟩,(threshold_vote (l _) p u k s _).mpr b⟩

theorem direct_iff :
    Direct m γ s H ↔ ∃ D, covered D m ∧ Model D γ H ∧ ∀ q ∈ m, records D s q := by
  constructor
  · rintro ⟨W,L,g,l,a⟩
    obtain ⟨R,c,f,b⟩ := complete_votes g (fun j => (l j).1) a
    exact ⟨R,c,⟨W,L,g,l,f⟩,b⟩
  rintro ⟨R,_,⟨W,L,g,l,f⟩,b⟩
  exact ⟨W,L,g,l,record_votes (fun j => (l j).1) f b⟩

theorem no_extra_quotes :
    Direct m γ s H ↔ ∃ D, Model D γ H ∧ ∀ q ∈ m, records D s q := by
  refine ⟨fun a => ?_,?_⟩
  · obtain ⟨R,_,b,p⟩ := direct_iff.mp a
    exact ⟨R,b,p⟩
  rintro ⟨R,⟨W,L,g,l,f⟩,b⟩
  exact ⟨W,L,g,l,record_votes (fun j => (l j).1) f b⟩


theorem model_any (D : Report ι) (γ : ℝ) :
    Model D γ anyLoss ↔ Implemented D γ False := by
  rw [implemented_iff]
  simp [Model,Permitted,Good,anyLoss]

theorem model_either (D : Report ι) (γ : ℝ) :
    Model D γ either ↔ Implemented D γ True := by
  rw [implemented_iff]
  simp [Model,Permitted,Good,either]

theorem model_signed (D : Report ι) (γ σ : ℝ) :
    Model D γ (signed σ) ↔ Fixed D γ σ := by
  rw [fixed_curve]
  rfl

/-- Direct tests compare the observations against all weak null fits.
The unrestricted witness may be required to make every vote strict. -/
def directCosts (ι : Type) [DecidableEq ι] (γ : ℝ) (s : Bool) (H : Shape) : Set ℕ :=
  {n | ∃ m : Menu ι, m.length = n ∧ Direct m γ s anyLoss ∧ ¬ Direct m γ false H}

theorem cost_eq (s : Bool) {N : Report ι → Prop} (eq : ∀ D, Model D γ H ↔ N D) :
    directCosts ι γ s H = sizes ι γ s N := by
  ext n
  constructor
  · rintro ⟨m,len,f,z⟩
    obtain ⟨R,c,u,q⟩ := direct_iff.mp f
    refine ⟨m,R,len,c,(model_any _ _).mp u,q,?_⟩
    rintro ⟨D,p,a⟩
    exact z (no_extra_quotes.mpr ⟨D,(eq _).mpr p,a⟩)
  rintro ⟨m,R,len,c,u,q,z⟩
  refine ⟨m,len,direct_iff.mpr ⟨R,c,(model_any _ _).mpr u,q⟩,?_⟩
  intro p
  obtain ⟨D,v,a⟩ := no_extra_quotes.mp p
  exact z ⟨D,(eq _).mp v,a⟩

theorem directTable (hg : 0 < γ) (hu : γ ≤ 1) (dir : σ = 1 ∨ σ = -1) (s : Bool) :
    directCosts (Fin 2) γ s (signed σ) = ∅ ∧ directCosts (Fin 2) γ s either = ∅ ∧
    (∀ n : ℕ, 3 ≤ n → IsLeast (directCosts (Fin n) γ s (signed σ)) 3) ∧
    IsLeast (directCosts (Fin 3) γ s either) 8 ∧
    (∀ n : ℕ, 4 ≤ n → IsLeast (directCosts (Fin n) γ s either) 4) := by
  have free (n : ℕ) : directCosts (Fin n) γ s either =
      sizes (Fin n) γ s (fun D => Implemented D γ True) := cost_eq s (fun D => model_either D γ)
  have fix (n : ℕ) : directCosts (Fin n) γ s (signed σ) =
      sizes (Fin n) γ s (fun D => Fixed D γ σ) := cost_eq s (fun D => model_signed D γ σ)
  simp only [free,fix]
  exact ⟨(two γ s σ).2,(two γ s σ).1,fun n h => exactFixed n h hg hu s dir,
    rawBinaryEight hg hu s,fun n h => exactFour n h hg hu s⟩

end
end MSS.Binary

#check MSS.Binary.threshold_exists
#print axioms MSS.Binary.threshold_exists
#check MSS.Binary.threshold_vote
#print axioms MSS.Binary.threshold_vote
#check MSS.Binary.complete_votes
#print axioms MSS.Binary.complete_votes
#check MSS.Binary.direct_iff
#print axioms MSS.Binary.direct_iff
#check MSS.Binary.cost_eq
#print axioms MSS.Binary.cost_eq
#check MSS.Binary.directTable
#print axioms MSS.Binary.directTable
