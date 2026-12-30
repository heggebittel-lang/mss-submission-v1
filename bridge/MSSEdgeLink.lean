import MSSNumberLink

/-! Outside incidence uses every source of each exterior knot, including
both sources at a tie. It forgets prices only after reading those trades. -/
namespace MSS.Link.Numbering
open Kodd Kodd.OrderedReport
open scoped Classical
noncomputable section
variable {n K : ℕ} {F : Type*} [Field F] [LinearOrder F]
  {D : Dataset n F} {τ : Ori}

def Raw (N : CriticalNormalForm D τ K) (i j : Fin n) :=
  ∃ u ∈ D.stars, u ≠ N.focal ∧ u.target = j ∧ ∃ k ∈ u.knots, i ∈ k.sources

theorem singlePay (N : CriticalNormalForm D τ K) {i j z : Fin n}
    (h : Raw N i j) (g : Raw N i z) : j = z := by
  obtain ⟨u,p,q,rfl,k,a,b⟩ := h
  obtain ⟨w,r,s,rfl,l,c,d⟩ := g
  exact congrArg StarSpec.target (ordered_outside_source_unique D _ N.mem_focal
    N.source_rows_nodup _ _ p r q s _ _ a c i b d)

theorem legal (N : CriticalNormalForm D τ K) {i j : Fin n} (h : Raw N i j) :
    j ≠ N.focal.target ∧ j ≠ i := by
  obtain ⟨u,p,q,rfl,k,a,b⟩ := h
  exact ⟨fun h => q (List.inj_on_of_nodup_map D.targets_nodup p N.mem_focal h),
    (u.nonself _ a _ b).symm⟩

theorem range (N : CriticalNormalForm D τ K) (j : Fin n) :
    (∃ i, Raw N i j) ↔ j ∈ activeTargetSet D N.focal := by
  constructor
  · rintro ⟨i,u,p,q,rfl,k,a,b⟩
    have ne : u.knots ≠ [] := by intro h; simp [h] at a
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨u,(mem_activeOutside D N.focal u).mpr ⟨p,q,ne⟩,rfl⟩)
  intro t
  obtain ⟨u,p,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp t)
  obtain ⟨a,b,c⟩ := (mem_activeOutside D N.focal u).mp p
  obtain ⟨k,h⟩ := List.exists_mem_of_ne_nil _ c
  exact ⟨_,u,a,b,rfl,k,h,k.rep_mem⟩

def outside (N : CriticalNormalForm D τ K) (f : Fin n → ℕ) : Finset (ℕ × ℕ) :=
  (Finset.univ.filter fun e : Fin n × Fin n => Raw N e.1 e.2).image
    (fun e => (f e.1,f e.2))

theorem mem (N : CriticalNormalForm D τ K) (f : Fin n → ℕ) (x y : ℕ) :
    (x,y) ∈ outside N f ↔ ∃ i j, Raw N i j ∧ f i = x ∧ f j = y := by
  simp [outside,Prod.exists]

theorem recover (N : CriticalNormalForm D τ K) {f : Fin n → ℕ}
    (p : Function.Injective f) (i j : Fin n) : (f i,f j) ∈ outside N f ↔ Raw N i j := by
  simp [mem,p.eq_iff]

variable [IsStrictOrderedRing F]

theorem sources (N : CriticalNormalForm D τ K) (i : Fin n) :
    (∃ j, Raw N i j) ↔ i = N.head ∨ i ∈ (everyOther N.tail).map KnotClass.rep := by
  have e := N.sources_eq
  have t := (ordered_source_used_outside_iff D N.focal N.mem_focal i).symm.trans
    (actualSourceUsedOutside_iff _ _ i (ordered_outside_singleton_rows D N.focal))
  rw [e,Finset.mem_insert,List.mem_toFinset] at t
  rw [← t]
  constructor
  · rintro ⟨_,u,h,b,_,k,p,q⟩
    exact ⟨u,h,b,k,p,q⟩
  rintro ⟨u,h,b,k,p,q⟩
  exact ⟨_,u,h,b,rfl,k,p,q⟩

end
end MSS.Link.Numbering
#check MSS.Link.Numbering.singlePay
#print axioms MSS.Link.Numbering.singlePay
#check MSS.Link.Numbering.legal
#print axioms MSS.Link.Numbering.legal
#check MSS.Link.Numbering.range
#print axioms MSS.Link.Numbering.range
#check MSS.Link.Numbering.recover
#print axioms MSS.Link.Numbering.recover
#check MSS.Link.Numbering.sources
#print axioms MSS.Link.Numbering.sources
