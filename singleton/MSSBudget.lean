import MSSLift
import Kodd.OrderedCommonLower
namespace MSS.Singleton
open Kodd Kodd.OrderedReport Kodd.OpenDesign
variable {n K : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def admissible (common : Bool) (D : Dataset n F) (k : ℕ) :=
  if common then D.CommonFits k else D.FixedFits .plus k

def separates (common : Bool) (D : Dataset n F) (k : ℕ) :=
  admissible common D (k+1) ∧ ¬ admissible common D k

def price (common : Bool) (k : ℕ) := k+2+(k+3)/2 + (if common then 1 else 0)

theorem lower (b : Bool) (D : Dataset n F) (h : separates b D K) :
    K+3 ≤ n ∧ price b K ≤ D.queryCount := by
  cases b <;> simp only [separates,admissible,Bool.false_eq_true,if_false,if_true] at h
  · exact ⟨by by_contra! l; exact h.2 (no_fixed_separator_low_dimension K (by omega) D .plus h.1),
      fixed_lower D .plus K h.1 h.2⟩
  · exact ⟨by by_contra! l; exact h.2 (no_common_separator_low_dimension K (by omega) D h.1),
      common_budget_lower D K h.1 h.2⟩

theorem openReports (b : Bool) (hn : K+3 ≤ n) :
    ∃ (ι : Type) (_ : Fintype ι) (S : Support n ι) (U : Set (ι → ℝ)),
      IsOpen U ∧ U.Nonempty ∧ ∀ a ∈ U, ∃ ha : ∀ i, 0 < a i,
        (S.normalize a ha).queryCount = price b K ∧ separates b (S.normalize a ha) K := by
  cases b
  · obtain ⟨l,u,α,op,ne,_,h⟩ := fixed_open_attainment hn
    refine ⟨_,inferInstance,optSupport hn (by decide : 0 ≤ 1),_,op,ne,?_⟩
    intro a ha
    obtain ⟨p,q,r⟩ := h a ha
    exact ⟨p,opt_queryCount hn _ p,⟨α,q⟩,r⟩
  · obtain ⟨l,u,α,op,ne,_,h⟩ := common_open_attainment hn
    refine ⟨_,inferInstance,optSupport hn (by decide : 1 ≤ 1),_,op,ne,?_⟩
    intro a ha
    obtain ⟨p,q,r⟩ := h a ha
    exact ⟨p,opt_queryCount hn _ p,⟨α,q⟩,r⟩

def costs (n : ℕ) (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (b : Bool) (K : ℕ) : Set ℕ := {q | ∃ D : Dataset n F, D.queryCount = q ∧ separates b D K}

theorem realMinimum (b : Bool) (hn : K+3 ≤ n) : IsLeast (costs n ℝ b K) (price b K) := by
  obtain ⟨ι,ft,S,U,_,⟨a,m⟩,h⟩ := openReports b hn
  obtain ⟨p,c,r⟩ := h a m
  exact ⟨⟨_,c,r⟩,by rintro _ ⟨D,rfl,s⟩; exact (lower b D s).2⟩

theorem subfieldMinimum (B : Subfield ℝ) (b : Bool) (hn : K+3 ≤ n) :
    IsLeast (costs n B b K) (price b K) := by
  obtain ⟨ι,ft,S,U,op,ne,h⟩ := openReports b hn
  let f : (ι → ℚ) → ι → ℝ := fun a i => a i
  have dense : DenseRange f := DenseRange.piMap (fun _ : ι => Rat.denseRange_cast)
  obtain ⟨a,m⟩ := dense.exists_mem_open op ne
  obtain ⟨p,c,r⟩ := h (f a) m
  have pos : ∀ i, 0 < a i := by
    intro i
    have x : 0 < (a i : ℝ) := p i
    exact_mod_cast x
  let D := S.normalize a pos
  have eq (τ : Ori) (k : ℕ) :
      (ofRat B D).FixedFits τ k ↔ (S.normalize (f a) p).FixedFits τ k :=
    (ofRat_subfield_fixedFits B D τ k).trans (fixedFits_cast_iff S a pos p τ k).symm
  have iff (k : ℕ) : admissible b (ofRat B D) k ↔ admissible b (S.normalize (f a) p) k := by
    cases b <;> simp [admissible,commonFits_iff,eq]
  refine ⟨⟨ofRat B D,?_,(iff _).mpr r.1,fun z => r.2 ((iff _).mp z)⟩,?_⟩
  · rw [ofRat_count,← c,Support.queryCount]
    exact (S.queryCount (f a) p).symm
  · rintro _ ⟨D',rfl,s⟩
    exact (lower b D' s).2

theorem emptyCosts (b : Bool) (hn : n ≤ K+2) : costs n F b K = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨D,_,h⟩
  have := (lower b D h).1
  omega

end MSS.Singleton
#check Kodd.OrderedReport.fixed_lower
#print axioms Kodd.OrderedReport.fixed_lower
#check Kodd.OrderedReport.common_lower
#print axioms Kodd.OrderedReport.common_lower
#check Kodd.OpenDesign.fixed_open_attainment
#print axioms Kodd.OpenDesign.fixed_open_attainment
#check Kodd.OpenDesign.common_open_attainment
#print axioms Kodd.OpenDesign.common_open_attainment
#check MSS.Singleton.lower
#print axioms MSS.Singleton.lower
#check MSS.Singleton.openReports
#print axioms MSS.Singleton.openReports
#check MSS.Singleton.realMinimum
#print axioms MSS.Singleton.realMinimum
#check MSS.Singleton.subfieldMinimum
#print axioms MSS.Singleton.subfieldMinimum
#check MSS.Singleton.emptyCosts
#print axioms MSS.Singleton.emptyCosts
