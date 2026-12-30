import MSSEdgeLink
import MSSGraphLabels

/-! Appendix H. Every report at the critical budget with a fixed-start
obstruction gives an incidence in the counted family. The count is a
count of structural incidence sets, with no numerical thresholds. -/
namespace MSS.Link.Numbering
open Kodd Kodd.OrderedReport MSS.Incidence
variable {n K : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Dataset n F} {τ : Ori}

def Family (n K : ℕ) := {E : Trades // Incidence.Critical ((K+1)/2) ((K+2)/2) (n-1) E}

theorem inFamily (N : CriticalNormalForm D τ K) :
    ∃ f : Fin n → ℕ, Function.Injective f ∧ (∀ i, f i < n) ∧ f N.focal.target = 0 ∧
    (N.focal.knots.map KnotClass.rep).map f = List.range' 1 (K+2) ∧
    Incidence.Critical ((K+1)/2) ((K+2)/2) (n-1) (outside N f) := by
  obtain ⟨f,g,r,z,p,l,u,v⟩ := labels N
  obtain ⟨h,q⟩ : ∃ h : Bool, f N.head = (if h then 0 else 1) := by
    rcases N.head_choice with a|a
    · exact ⟨false,by rw [a,p]; rfl⟩
    exact ⟨true,by rw [a,z]; rfl⟩
  refine ⟨f,g,r,z,l,⟨h,?_⟩,?_,?_,?_⟩
  · intro x
    have eq : (∃ y, (x,y) ∈ outside N f) ↔
        x = f N.head ∨ x ∈ ((everyOther N.tail).map KnotClass.rep).map f := by
      constructor
      · rintro ⟨y,m⟩
        obtain ⟨i,j,a,rfl,_⟩ := (mem N f _ _).mp m
        rcases (sources N i).mp ⟨_,a⟩ with e|e
        · exact Or.inl (congrArg f e)
        exact Or.inr (List.mem_map_of_mem e)
      rintro (rfl|m)
      · obtain ⟨j,a⟩ := (sources N N.head).mpr (.inl rfl)
        exact ⟨_,(recover N g _ _).mpr a⟩
      obtain ⟨i,e,rfl⟩ := List.mem_map.mp m
      obtain ⟨j,a⟩ := (sources N i).mpr (.inr e)
      exact ⟨_,(recover N g _ _).mpr a⟩
    rw [eq,q,u,List.mem_range',SourceLabel]
    apply or_congr_right
    constructor
    · rintro ⟨i,a,b⟩
      omega
    rintro ⟨a,b,c⟩
    exact ⟨(x-3)/2,by omega,by omega⟩
  · intro x y t m w
    obtain ⟨i,j,a,rfl,rfl⟩ := (mem N f _ _).mp m
    obtain ⟨k,b,c,e,rfl⟩ := (mem N f _ _).mp w
    obtain rfl := g e
    exact congrArg f (singlePay N a c)
  · intro x y m
    obtain ⟨i,j,a,rfl,rfl⟩ := (mem N f _ _).mp m
    obtain ⟨b,c⟩ := legal N a
    have t : f j ≠ 0 := fun y => b (g (y.trans z.symm))
    exact ⟨Nat.pos_of_ne_zero t,by have := r j; omega,g.ne c⟩
  intro y a b
  have m : 2*y ∈ ((everyOther (N.second::N.tail)).map KnotClass.rep).map f := by
    rw [v,List.mem_range']
    exact ⟨y-1,by omega,by omega⟩
  obtain ⟨j,d,e⟩ := List.mem_map.mp m
  obtain ⟨i,a⟩ := (range N j).mpr (N.even_targets (List.mem_toFinset.mpr d))
  rw [← e]
  exact ⟨_,(recover N g _ _).mpr a⟩

theorem classified (D : Dataset n F) (τ : Ori) (k : 1 ≤ K)
    (p : D.FixedFits τ (K+1)) (q : ¬D.FixedFits τ K) (b : D.queryCount ≤ fixedBudget K) :
    D.queryCount = fixedBudget K ∧
    ∃ (N : CriticalNormalForm D τ K) (f : Fin n → ℕ) (E : Family n K),
      Function.Injective f ∧ (∀ i, f i < n) ∧ f N.focal.target = 0 ∧
      (N.focal.knots.map KnotClass.rep).map f = List.range' 1 (K+2) ∧
      (∀ i j, (f i,f j) ∈ E.val ↔ Raw N i j) ∧ E.val.card = D.queryCount-N.focal.queryCount := by
  have c := le_antisymm b (fixed_lower D τ K p q)
  obtain ⟨N⟩ := ordered_normal_form_exists D τ k p q c
  obtain ⟨f,g,r,z,l,h⟩ := inFamily N
  refine ⟨c,N,f,⟨_,h⟩,g,r,z,l,recover N g,?_⟩
  change (outside N f).card = _
  rw [tradeCount h,N.outside_count]
  omega

theorem familyCount (n K : ℕ) (hn : K+3 ≤ n) :
    let t := (K+1)/2
    let ell := n-K-3
    Nat.card (Family n K) = if K%2 = 0 then 2*(t+1).factorial
      else (3*t^2+3*t+1+2*ell*(t+1))*t.factorial := by
  intro t ell
  unfold Family
  by_cases even : K%2 = 0
  · rw [if_pos even,show (K+2)/2 = t+1 by omega,show n-1 = 2*t+2+ell by omega]
    exact evenTradeCount _ _
  rw [if_neg even,show (K+2)/2 = t by omega,show n-1 = 2*t+1+ell by omega]
  exact oddTradeCount _ _

end MSS.Link.Numbering
#check MSS.Link.Numbering.inFamily
#print axioms MSS.Link.Numbering.inFamily
#check MSS.Link.Numbering.classified
#print axioms MSS.Link.Numbering.classified
#check MSS.Link.Numbering.familyCount
#print axioms MSS.Link.Numbering.familyCount
