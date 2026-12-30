import MSSBehaviorLink

/-! The two directions of translation on singleton supports. -/
namespace MSS.Link
open PL Kodd
noncomputable section
variable {n : ℕ} {D : Report (Fin n)} {E : Finset (CompensationArc n)}
  {v : CompensationArc n → ℝ} {hv : ∀ e ∈ E, 0 < v e}

def Arcs (D : Report (Fin n)) (E : Finset (CompensationArc n))
    (v : CompensationArc n → ℝ) :=
  ∀ j S t, D.asks j S t ↔ ∃ e ∈ E, arcTarget e = j ∧ {arcSource e} = S ∧ v e = t

theorem pair_ext {e f : CompensationArc n} (h : arcTarget e = arcTarget f)
    (g : ({arcSource e} : Finset (Fin n)) = {arcSource f}) : e = f :=
  Subtype.ext (Prod.ext (Finset.singleton_inj.mp g) h)

theorem Arcs.tracks (h : Arcs D E v) (p : ∀ e ∈ E, 0 < v e) :
    Tracks D (singletonQueries E v p) := by
  intro j S t
  rw [h]
  constructor
  · rintro ⟨e,m,rfl,rfl,rfl⟩
    exact ⟨arcQuery e _ (p e m),(mem_singletonQueries _ _ _ _).mpr ⟨e,m,rfl⟩,rfl,rfl,rfl⟩
  rintro ⟨q,m,rfl,rfl,rfl⟩
  obtain ⟨e,x,rfl⟩ := (mem_singletonQueries _ _ _ _).mp m
  exact ⟨e,x,rfl,rfl,rfl⟩

theorem Arcs.read (h : Arcs D E v) {e : CompensationArc n} (t : ℝ) :
    D.asks (arcTarget e) {arcSource e} t ↔ e ∈ E ∧ v e = t := by
  rw [h]
  constructor
  · rintro ⟨f,m,j,s,u⟩
    have eq := pair_ext j s
    subst f
    exact ⟨m,u⟩
  exact fun ⟨m,u⟩ => ⟨e,m,rfl,rfl,u⟩

theorem Arcs.single (h : Arcs D E v) : Space.Single D := by
  intro j S t a
  obtain ⟨e,_,_,s,_⟩ := (h _ _ _).mp a
  exact ⟨_,s.symm⟩

theorem Arcs.size (h : Arcs D E v) : D.support.card = E.card := by
  let f := fun e : CompensationArc n => (arcTarget e,({arcSource e} : Finset (Fin n)))
  have i : Function.Injective f := fun _ _ u =>
    pair_ext (congrArg Prod.fst u) (congrArg Prod.snd u)
  have eq : D.support = E.image f := by
    ext ⟨j,S⟩
    rw [D.mem,Finset.mem_image]
    constructor
    · rintro ⟨t,m⟩
      obtain ⟨e,b,a,c,_⟩ := (h _ _ _).mp m
      exact ⟨e,b,Prod.ext a c⟩
    rintro ⟨e,b,r⟩
    exact ⟨v e,(h _ _ _).mpr ⟨e,b,congrArg Prod.fst r,congrArg Prod.snd r,rfl⟩⟩
  rw [eq,Finset.card_image_of_injective _ i]

theorem toArcs (h : Space.Single D) :
    ∃ (E : Finset (CompensationArc n)) (v : CompensationArc n → ℝ),
      (∀ e ∈ E, 0 < v e) ∧ Arcs D E v := by
  classical
  let E := Finset.univ.filter fun e : CompensationArc n =>
    (arcTarget e,({arcSource e} : Finset (Fin n))) ∈ D.support
  have existsT (e) (he : e ∈ E) : ∃ t, D.asks (arcTarget e) {arcSource e} t :=
    (D.mem _ _).mp (Finset.mem_filter.mp he).2
  let a (e : CompensationArc n) := if m : e ∈ E then (existsT e m).choose else 1
  have w (e) (he : e ∈ E) : D.asks (arcTarget e) {arcSource e} (a e) := by
    simp only [a,dif_pos he]
    exact (existsT e he).choose_spec
  refine ⟨E,a,fun e m => (D.legal _ _ _ (w e m)).2.2,fun j S t => ?_⟩
  constructor
  · intro m
    obtain ⟨i,rfl⟩ := h j S t m
    have ne : j ≠ i := by simpa using (D.legal _ _ _ m).2.1
    let e : CompensationArc n := ⟨(i,j),ne.symm⟩
    have u : e ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(D.mem _ _).mpr ⟨_,m⟩⟩
    exact ⟨e,u,rfl,rfl,D.unique _ _ _ _ (w _ u) m⟩
  rintro ⟨e,b,rfl,rfl,rfl⟩
  exact w e b

def report (E : Finset (CompensationArc n)) (v : CompensationArc n → ℝ)
    (hv : ∀ e ∈ E, 0 < v e) : Report (Fin n) where
  asks j S t := ∃ e ∈ E, arcTarget e = j ∧ {arcSource e} = S ∧ v e = t
  legal := by
    rintro j S t ⟨e,b,rfl,rfl,rfl⟩
    exact ⟨Finset.singleton_nonempty _,by simp [(arc_nonself e).symm],hv _ b⟩
  unique := by
    rintro j S t u ⟨e,_,rfl,rfl,rfl⟩ ⟨f,_,x,y,rfl⟩
    rw [pair_ext x y]
  nodes j := thresholdKeys (singletonQueries E v hv) j
  cover := by
    intro j t
    rw [thresholdKeys_mem]
    constructor
    · rintro ⟨q,m,rfl⟩
      obtain ⟨r,h⟩ := List.mem_filter.mp m
      obtain ⟨e,u,rfl⟩ := (mem_singletonQueries _ _ _ _).mp r
      exact ⟨_,e,u,of_decide_eq_true h,rfl,rfl⟩
    rintro ⟨_,e,u,rfl,rfl,rfl⟩
    exact ⟨arcQuery e _ (hv e u),List.mem_filter.mpr
      ⟨(mem_singletonQueries _ _ _ _).mpr ⟨e,u,rfl⟩,decide_eq_true rfl⟩,rfl⟩
  sorted := by
    intro j y
    rw [orderedTimes,← groupStar_thresholds]
    exact normalizedBundleData_ordered _ _ (groupStar_mem _ j)

theorem report_spec (E : Finset (CompensationArc n)) (v : CompensationArc n → ℝ)
    (p : ∀ e ∈ E, 0 < v e) : Arcs (report E v p) E v := fun _ _ _ => Iff.rfl

def Orders (D : Report (Fin n)) (b : Bool) : Set ℕ :=
  {k | ∃ s : Bool, (b = true ∨ s = true) ∧ ∃ α, Pinned D s k α}

def FreeOrders (D : Report (Fin n)) : Set ℕ :=
  {k | ∃ α, Independent D k α}

theorem Arcs.orders (h : Arcs D E v) (p : ∀ e ∈ E, 0 < v e) (b : Bool) :
    Orders D b = Singleton.localOrders E v p (Singleton.policy b) := by
  ext k
  have r := h.tracks p
  constructor
  · rintro ⟨s,u,α,a⟩
    refine ⟨dir s,u.imp_right (fun t => by rw [t]; rfl),α,(r.fixed _ _ _).mpr ?_⟩
    rwa [sign_dir]
  rintro ⟨τ,u,α,a⟩
  exact ⟨sign τ,u.imp_right (fun t => by rw [t]; rfl),α,(r.fixed _ _ _).mp a⟩

theorem Arcs.free (h : Arcs D E v) (p : ∀ e ∈ E, 0 < v e) (k : ℕ) :
    k ∈ FreeOrders D ↔ ∃ α, freeAt (singletonData E v p) k α :=
  exists_congr fun α => ((h.tracks p).free k α).symm

end
end MSS.Link
#check MSS.Link.Arcs.tracks
#print axioms MSS.Link.Arcs.tracks
#check MSS.Link.Arcs.read
#print axioms MSS.Link.Arcs.read
#check MSS.Link.Arcs.size
#print axioms MSS.Link.Arcs.size
#check MSS.Link.toArcs
#print axioms MSS.Link.toArcs
#check MSS.Link.report_spec
#print axioms MSS.Link.report_spec
#check MSS.Link.Arcs.orders
#print axioms MSS.Link.Arcs.orders
#check MSS.Link.Arcs.free
#print axioms MSS.Link.Arcs.free
