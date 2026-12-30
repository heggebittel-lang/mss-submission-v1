import MSSFieldThree
import Kodd.OrderedWitnessBridge

/-! A field-valued dataset determines at most one threshold for each
directed trade, including every member of a tied knot. -/
namespace MSS.ThreeEdges
open Kodd Kodd.OrderedReport
noncomputable section
variable {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def readings (D : Dataset n F) : List (Pair n) :=
  D.stars.flatMap fun st => st.knots.flatMap fun k => k.sources.toList.map (·,st.target)

omit [IsStrictOrderedRing F] in
theorem count (D : Dataset n F) : (readings D).length = D.queryCount := by
  simp [readings,Dataset.queryCount,List.length_flatMap]
  rfl

def atPrice (D : Dataset n F) (e : Pair n) (v : F) :=
  ∃ st ∈ D.stars, ∃ k ∈ st.knots, e.1 ∈ k.sources ∧ st.target = e.2 ∧ k.threshold = v

omit [IsStrictOrderedRing F] in
theorem observed (D : Dataset n F) (e : Pair n) :
    e ∈ (readings D).toFinset ↔ ∃ v, atPrice D e v := by
  simp only [List.mem_toFinset,readings,List.mem_flatMap,List.mem_map,Finset.mem_toList]
  constructor
  · rintro ⟨st,u,k,m,i,p,rfl⟩
    exact ⟨_,st,u,k,m,p,rfl,rfl⟩
  rintro ⟨_,st,u,k,m,p,t,_⟩
  exact ⟨st,u,k,m,e.1,p,Prod.ext rfl t⟩

omit [IsStrictOrderedRing F] in
theorem unique (D : Dataset n F) (e : Pair n) (v w : F)
    (hv : atPrice D e v) (hw : atPrice D e w) : v = w := by
  obtain ⟨st,u,k,m,p,t,rfl⟩ := hv
  obtain ⟨s,b,l,c,q,y,rfl⟩ := hw
  have eq : st = s := List.inj_on_of_nodup_map D.targets_nodup u b (t.trans y.symm)
  subst s
  rw [source_attribute_unique_knot st m c p q]

omit [IsStrictOrderedRing F] in
theorem data (D : Dataset n F) :
    ∃ a : Pair n → F, (∀ e ∈ (readings D).toFinset, 0 < a e) ∧
      (∀ e ∈ (readings D).toFinset, e.1 ≠ e.2) ∧
      ∀ e v, atPrice D e v → a e = v := by
  classical
  let a := fun e => if p : ∃ v, atPrice D e v then p.choose else 1
  have h (e) (m : e ∈ (readings D).toFinset) : atPrice D e (a e) := by
    have t := (observed D e).mp m
    simp only [a,dif_pos t]
    exact t.choose_spec
  refine ⟨a,?_,?_,?_⟩
  · intro e m
    obtain ⟨_,_,k,_,_,_,u⟩ := h e m
    exact u ▸ k.threshold_pos
  · intro e m
    obtain ⟨st,_,k,p,z,y,_⟩ := h e m
    rw [← y]
    exact st.nonself k p _ z
  intro e v w
  exact unique D e _ v (h e ((observed D e).mpr ⟨v,w⟩)) w

theorem linearSecants (st : StarSpec n F) (x : Fin n → F) (s : F)
    (m : ∀ k ∈ st.knots, x k.rep = k.threshold * s) :
    positiveSecants x st = List.replicate st.knots.length s := by
  have tail (ks : List (KnotClass n F)) (a : F)
      (p : ∀ k ∈ ks, a < k.threshold)
      (z : ks.Pairwise fun i j => i.threshold < j.threshold)
      (v : ∀ k ∈ ks, x k.rep = k.threshold*s) :
      secantTail x a (a*s) ks = List.replicate ks.length s := by
    induction ks generalizing a with
    | nil => rfl
    | cons k ks ih =>
      have t := p k (List.mem_cons_self ..)
      have e := List.pairwise_cons.mp z
      simp only [secantTail,List.length_cons,List.replicate_succ,v k (List.mem_cons_self ..)]
      rw [← sub_mul,mul_comm (k.threshold-a),mul_div_cancel_right₀ _ (sub_pos.mpr t).ne',
        ih k.threshold e.1 e.2 (fun j w => v j (List.mem_cons_of_mem _ w))]
  have o := st.threshold_strict
  unfold positiveSecants
  cases eq : st.knots with
  | nil => rfl
  | cons k ks =>
    rw [eq] at m o
    obtain ⟨p,h⟩ := List.pairwise_cons.mp o
    simp only [List.length_cons,List.replicate_succ,m k (List.mem_cons_self ..)]
    rw [mul_comm k.threshold s,mul_div_cancel_right₀ _ k.threshold_pos.ne',
      mul_comm s k.threshold,tail ks k.threshold p h (fun i u => m i (List.mem_cons_of_mem _ u))]

theorem fromLines (D : Dataset n F) (τ : Ori) (x l : Fin n → F)
    (p : ∀ i, 0 < x i) (q : ∀ j, 0 < l j)
    (t : ∀ e v, atPrice D e v → x e.1 = v*l e.2)
    (u : ∀ j, compatibleEntry (l j-x j) τ) : D.FixedFits τ 0 := by
  have a (st) (m : st ∈ D.stars) (k) (b : k ∈ st.knots) (i) (z : i ∈ k.sources) :
      x i = k.threshold * l st.target :=
    t (i,st.target) _ ⟨st,m,k,b,z,rfl,rfl⟩
  refine (fixedFits_iff_exists D τ 0).mpr ⟨x,⟨p,?_,?_⟩,?_⟩
  · intro st m k b i z
    rw [a st m k b i z,a st m k b k.rep k.rep_mem]
  · intro st m
    rw [StrictGainOrder,List.pairwise_map]
    apply st.threshold_strict.imp_of_mem
    intro i j f g b
    rw [a st m _ f i.rep i.rep_mem,a st m _ g j.rep j.rep_mem]
    exact mul_lt_mul_of_pos_right b (q _)
  intro st m
  have c := linearSecants st x (l st.target) (fun k b => a st m k b _ k.rep_mem)
  have d (s t : F) (v : compatibleEntry (s-t) τ) (r : ℕ) :
      ∀ z ∈ differences t (List.replicate r s), compatibleEntry z τ := by
    induction r generalizing t with
    | zero => simp [differences]
    | succ r ih =>
      simp only [List.replicate_succ,differences,List.mem_cons]
      rintro z (rfl|w)
      · exact v
      exact ih s (by cases τ <;> simp [compatibleEntry]) z w
  rw [curvatureDiffs,c,reversal_zero_iff]
  exact d _ _ (u _) _

theorem unconditional (D : Dataset n F) (b : D.queryCount ≤ 3) : D.CommonFits 0 := by
  obtain ⟨a,p,s,h⟩ := data D
  have r : (readings D).toFinset.card ≤ 3 :=
    (readings D).toFinset_card_le.trans ((count D).le.trans b)
  obtain ⟨τ,x,l,g,d,o,f⟩ := atMostThree p s r
  have u := fromLines D τ x l g d (fun e v t => by
    rw [← h e v t]
    exact o e ((observed D e).mpr ⟨v,t⟩)) f
  rw [commonFits_iff]
  cases τ
  · exact Or.inl u
  exact Or.inr u

end
end MSS.ThreeEdges
#check MSS.ThreeEdges.count
#print axioms MSS.ThreeEdges.count
#check MSS.ThreeEdges.observed
#print axioms MSS.ThreeEdges.observed
#check MSS.ThreeEdges.unique
#print axioms MSS.ThreeEdges.unique
#check MSS.ThreeEdges.linearSecants
#print axioms MSS.ThreeEdges.linearSecants
#check MSS.ThreeEdges.fromLines
#print axioms MSS.ThreeEdges.fromLines
#check MSS.ThreeEdges.unconditional
#print axioms MSS.ThreeEdges.unconditional
