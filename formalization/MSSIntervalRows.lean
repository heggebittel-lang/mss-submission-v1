import MSSBisection
import MSSRawThree

/-! Appendix D.2. Input rows can repeat a trade. Construct the grids,
intersect repeated intervals and use one threshold for each trade. -/
namespace MSS.Interval
open PL Set Utility
noncomputable section
variable {ι E : Type} [DecidableEq ι] [Fintype E]

def fromRows (pay : E → ι) (gift : E → Finset ι) (lo hi : E → ℝ)
    (legal : ∀ e, (gift e).Nonempty ∧ pay e ∉ gift e ∧ 0 < lo e ∧ lo e ≤ hi e) :
    Survey ι E := by
  classical
  let vals (j : ι) := (Finset.univ.filter fun e => pay e = j).biUnion fun e => {lo e,hi e}
  have mem j t : t ∈ vals j ↔ ∃ e, pay e = j ∧ (t = lo e ∨ t = hi e) := by
    simp [vals]
  refine ⟨pay,gift,lo,hi,legal,fun j => (vals j).sort (· ≤ ·),
    fun j t => (Finset.mem_sort (s := vals j) (r := (· ≤ ·))).trans (mem j t),?_⟩
  intro j y
  apply MSS.Unit.times_of_pairwise
  · exact ((vals j).pairwise_sort (· ≤ ·) |>.and ((vals j).sort_nodup (· ≤ ·))).imp
      (fun p => lt_of_le_of_ne p.1 p.2)
  intro t h
  obtain ⟨e,_,rfl|rfl⟩ := (mem j t).mp ((Finset.mem_sort (s := vals j) (r := (· ≤ ·))).mp h)
  · exact (legal e).2.2.1
  exact (legal e).2.2.1.trans_le (legal e).2.2.2

namespace Survey
variable (D : Survey ι E)

def keys := Finset.univ.image fun e => (D.pay e,D.gift e)
abbrev Key := ↥D.keys

def key (e : E) : D.Key := ⟨(D.pay e,D.gift e),Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩⟩
def block (k : D.Key) := Finset.univ.filter fun e => D.key e = k

theorem inBlock (k : D.Key) (e : E) : e ∈ D.block k ↔ D.key e = k := by simp [block]

theorem populated (k : D.Key) : (D.block k).Nonempty := by
  obtain ⟨e,_,p⟩ := Finset.mem_image.mp k.property
  exact ⟨e,(D.inBlock _ _).mpr (Subtype.ext p)⟩

def lower (k : D.Key) := (D.block k).sup' (D.populated k) D.lo
def upper (k : D.Key) := (D.block k).inf' (D.populated k) D.hi

theorem intersection (k : D.Key) (t : ℝ) :
    t ∈ Icc (D.lower k) (D.upper k) ↔ ∀ e, D.key e = k → t ∈ Icc (D.lo e) (D.hi e) := by
  simp only [mem_Icc,lower,upper,Finset.sup'_le_iff,Finset.le_inf'_iff,inBlock]
  exact ⟨fun ⟨a,b⟩ e h => ⟨a e h,b e h⟩,fun h => ⟨fun e u => (h e u).1,fun e u => (h e u).2⟩⟩

def Overlap := ∀ k, D.lower k ≤ D.upper k

theorem sameKey (e f : E) :
    D.key e = D.key f ↔ D.pay e = D.pay f ∧ D.gift e = D.gift f := by
  exact ⟨fun h => ⟨congrArg (fun k : D.Key => k.val.1) h,
    congrArg (fun k : D.Key => k.val.2) h⟩,fun ⟨p,q⟩ => Subtype.ext (Prod.ext p q)⟩

theorem overlap_iff :
    D.Overlap ↔ ∀ i j, D.pay i = D.pay j → D.gift i = D.gift j → D.lo i ≤ D.hi j := by
  constructor
  · intro h i j p q
    have f := (D.intersection (D.key i) _).mp ⟨le_rfl,h _⟩
    exact (f i rfl).1.trans (f j ((D.sameKey _ _).mpr ⟨p.symm,q.symm⟩)).2
  intro a k
  simp only [lower,upper,Finset.sup'_le_iff,Finset.le_inf'_iff,inBlock]
  intro j f i e
  exact (D.sameKey i j).mp (e.trans f.symm) |>.elim (a i j)

theorem compressedLegal (h : D.Overlap) (k : D.Key) :
    k.val.2.Nonempty ∧ k.val.1 ∉ k.val.2 ∧ 0 < D.lower k ∧ D.lower k ≤ D.upper k := by
  obtain ⟨e,v⟩ := D.populated k
  have p := (D.inBlock k e).mp v
  obtain ⟨a,b,c,_⟩ := D.legal e
  have g := ((D.intersection k _).mp ⟨le_rfl,h k⟩ e p).1
  refine ⟨?_,?_,c.trans_le g,h k⟩
  · rw [← p]; exact a
  rw [← p]; exact b

def compressed (h : D.Overlap) : Survey ι D.Key :=
  fromRows (fun k => k.val.1) (fun k => k.val.2) D.lower D.upper (D.compressedLegal h)

variable (γ : ℝ) (σ : ι → ℝ)

theorem compress_iff :
    Feasible D γ σ ↔ ∃ h : D.Overlap, Feasible (D.compressed h) γ σ := by
  constructor
  · rintro ⟨W,L,u,a,g,l,c,m,z,v,f,e⟩
    choose rep r using D.populated
    have eq (k) : D.key (rep k) = k := (D.inBlock _ _).mp (r k)
    have inside (k) : a (rep k) ∈ Icc (D.lower k) (D.upper k) := by
      apply (D.intersection _ _).mpr
      intro j h
      obtain ⟨b,d⟩ := (D.sameKey _ _).mp ((eq k).trans h.symm)
      rw [e _ _ b d]
      exact (f j).1
    have ov : D.Overlap := fun k => (inside k).1.trans (inside k).2
    refine ⟨ov,W,L,u,fun k => a (rep k),g,l,c,m,z,v,fun k => ⟨inside k,?_⟩,?_⟩
    · change u (trade k.val.2 k.val.1 (a (rep k))) = 0
      have p : (D.pay (rep k),D.gift (rep k)) = k.val := congrArg Subtype.val (eq k)
      have b := congrArg Prod.fst p
      have d := congrArg Prod.snd p
      change D.pay (rep k) = k.val.1 at b
      change D.gift (rep k) = k.val.2 at d
      rw [← b,← d]
      exact (f _).2
    intro i j a b
    have ij : i = j := Subtype.ext (Prod.ext a b)
    rw [ij]
  rintro ⟨h,W,L,u,a,g,l,c,m,z,v,f,_⟩
  refine ⟨W,L,u,fun j => a (D.key j),g,l,c,m,z,v,fun j => ?_,?_⟩
  · exact ⟨(D.intersection (D.key j) _).mp (f _).1 j rfl,(f (D.key j)).2⟩
  intro i j b d
  exact congrArg a ((D.sameKey i j).mpr ⟨b,d⟩)

variable [Fintype ι] [Nonempty ι]

theorem compressedOptimum :
    Feasible D γ σ ↔ ∃ h : D.Overlap, ∃ δ,
      IsGreatest (Program (D.compressed h) γ σ) δ ∧ 0 < δ := by
  rw [D.compress_iff]
  exact exists_congr fun _ => positiveOptimum _ _ _

omit [Fintype E] [Fintype ι] [Nonempty ι] in
theorem disjoint {i j : E} (p : D.pay i = D.pay j) (s : D.gift i = D.gift j)
    (u : D.hi i < D.lo j) : ¬ Feasible D γ σ := by
  rintro ⟨_,_,_,a,_,_,_,_,_,_,f,e⟩
  have r := (f j).1.1
  rw [← e i j p s] at r
  exact u.not_ge (r.trans (f i).1.2)

end Survey
end
end MSS.Interval
#check MSS.Interval.Survey.intersection
#print axioms MSS.Interval.Survey.intersection
#check MSS.Interval.Survey.overlap_iff
#print axioms MSS.Interval.Survey.overlap_iff
#check MSS.Interval.Survey.compress_iff
#print axioms MSS.Interval.Survey.compress_iff
#check MSS.Interval.Survey.compressedOptimum
#print axioms MSS.Interval.Survey.compressedOptimum
#check MSS.Interval.Survey.disjoint
#print axioms MSS.Interval.Survey.disjoint
