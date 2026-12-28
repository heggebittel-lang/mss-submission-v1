import MSSUnitReport
namespace MSS.Unit
open Relation
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem weakArc (D : PL.Report ι) (j : ι) {a b : Option ι}
    (e : (reportGraph D j).weak a b) :
    (reportGraph D j).strict a b ∨ (reportGraph D j).weak b a := by
  obtain ⟨p,s,t,u,v,l⟩ := e
  rcases l.lt_or_eq with k|k
  · exact Or.inl ⟨p,s,t,u,v,k⟩
  exact Or.inr ⟨p,t,s,v,u,k.ge⟩

omit [Fintype ι] [DecidableEq ι] in
theorem weakPath (D : PL.Report ι) (j : ι) {a b : Option ι}
    (p : Reach (reportGraph D j) a b) :
    StrictPath (reportGraph D j) a b ∨ Reach (reportGraph D j) b a := by
  induction p with
  | refl => exact Or.inr .refl
  | @tail c b pr e ih =>
    rcases ih with ⟨u,v,l,s,r⟩|rev
    · exact Or.inl ⟨u,v,l,s,r.tail e⟩
    rcases weakArc D j e with s|r
    · exact Or.inl ⟨c,b,pr,s,.refl⟩
    exact Or.inr ((ReflTransGen.single r).trans rev)

omit [Fintype ι] in
theorem quotientPath (D : PL.Report ι) (j : ι) {a b : Option ι}
    (h : Space.Consistent D) :
    StrictPath (reportGraph D j) a b ↔
      Reach (reportGraph D j) a b ∧ ¬ Reach (reportGraph D j) b a := by
  obtain ⟨v,r⟩ := initial D j h
  have model : Fits (reportGraph D j) v := by
    obtain ⟨L,pos,loss,o⟩ := r
    refine ⟨pos,?_,?_⟩
    · rintro x y ⟨p,s,t,hs,ht,l⟩
      rw [← o _ _ _ hs,← o _ _ _ ht]
      exact (loss p).2.1.monotoneOn (occurrence_pos hs).le (occurrence_pos ht).le l
    rintro x y ⟨p,s,t,hs,ht,l⟩
    rw [← o _ _ _ hs,← o _ _ _ ht]
    exact (loss p).2.1 (occurrence_pos hs).le (occurrence_pos ht).le l
  constructor
  · intro path
    obtain ⟨u,w,l,e,r⟩ := path
    exact ⟨(l.tail ((reportGraph D j).strict_weak e)).trans r,
      fun k => (strictPath model ⟨u,w,l,e,r⟩).not_ge (respects model k)⟩
  rintro ⟨l,n⟩
  exact (weakPath D j l).resolve_right n
end MSS.Unit
#check MSS.Unit.quotientPath
#print axioms MSS.Unit.quotientPath


