import Kodd.OrderedSourceSlots
import Kodd.TerminalUpdate

set_option autoImplicit false

namespace Kodd.OrderedReport

variable {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- With no exterior incidence, the smoothing move can have either sign. -/
private theorem untouched_smoothing_escape (D : Data n F) (focal : Star n F)
    (α : Row n F) (i : Fin n) (v : F) (τ : Ori) (K : ℕ)
    (hhigh : fixedAt D τ (K+1) α) (hv : 0 < v)
    (hunused : unusedSourceOutside D focal i)
    (hno : ∀ s ∈ D.stars, s ≠ focal → s.knots ≠ [] → s.target ≠ i)
    (hdepth : ∀ st ∈ D.stars, st ≠ focal → st.knots.length ≤ K+1)
    (hfocalbase : ties focal (Function.update α i v) ∧
      increasingFrom 0 (gainValues focal (Function.update α i v)))
    (hfocal : reversalAtMost τ K (curvature focal (Function.update α i v))) :
    fixedAt D τ K (Function.update α i v) := by
  refine ⟨base_update_outside D focal α i v hhigh.1 hv hunused hfocalbase,?_⟩
  intro st hst
  by_cases heq : st = focal
  · exact heq ▸ hfocal
  by_cases ht : st.knots = []
  · simp only [curvature,ht,secantsFrom,differences]
    exact reversal_nil τ K
  have hg : ∀ k ∈ st.knots, rowEval k.rep (Function.update α i v) = rowEval k.rep α :=
    fun k hk => rowEval_update_of_unused _ _ _ _ (hunused st hst heq k hk).1
  have hz : directionNonnegative τ (α st.target - Function.update α i v st.target) := by
    rw [Function.update_of_ne (hno st hst heq ht),sub_self]
    cases τ <;> exact le_rfl
  exact target_monotone_reversal st α _ τ K hg hz
    (tighten_of_length_le τ K _ (hhigh.2 st hst) (by simpa using hdepth st hst heq))

private theorem split_last {A : Type*} {xs : List A} (h : xs ≠ []) :
    ∃ pre a, xs = pre ++ [a] :=
  ⟨xs.dropLast,xs.getLast h,(List.dropLast_concat_getLast h).symm⟩

private theorem internal_chord_untouched (D : Data n F) (st : Star n F) (α : Row n F)
    (τ : Ori) (K : Nat) (i : Fin n) (pre post : List (Knot n F)) (a k c : Knot n F)
    (hst : st ∈ D.stars) (hhigh : fixedAt D τ (K+1) α)
    (hknots : st.knots = pre ++ a::k::c::post) (hkrep : k.rep = basisRow i)
    (hkeep : ∀ q ∈ pre ++ a::c::post, q.rep i = 0)
    (htarget : st.target ≠ i)
    (hties : ∀ q ∈ st.knots, ∀ r ∈ q.sources, r i = q.rep i)
    (hab : a.threshold < k.threshold) (hbc : k.threshold < c.threshold)
    (hdepth : st.knots.length ≤ K+2)
    (houtside : ∀ s ∈ D.stars, s ≠ st → s.knots.length ≤ K+1)
    (hunused : unusedSourceOutside D st i)
    (hall : ∀ s ∈ D.stars, s ≠ st → s.knots ≠ [] → s.target ≠ i) :
    let v := chordMean (rowEval a.rep α) (rowEval c.rep α)
      (k.threshold-a.threshold) (c.threshold-k.threshold)
    fixedAt D τ K (Function.update α i v) := by
  classical
  let v := chordMean (rowEval a.rep α) (rowEval c.rep α)
    (k.threshold-a.threshold) (c.threshold-k.threshold)
  let β := Function.update α i v
  have hgain := (hhigh.1.2 st hst).2
  have hgains : gainValues st α = (pre.map (fun q => rowEval q.rep α)) ++
      rowEval a.rep α :: rowEval k.rep α :: rowEval c.rep α ::
      (post.map (fun q => rowEval q.rep α)) := by simp [gainValues, hknots]
  rw [hgains] at hgain
  have hinc := increasingFrom_all_lt 0 _ hgain
  have ha : 0 < rowEval a.rep α := hinc _ (by simp)
  have hac : rowEval a.rep α < rowEval c.rep α := by
    have hafter := increasingFrom_after 0 (rowEval a.rep α)
      (pre.map (fun q => rowEval q.rep α)) _ hgain
    exact hafter.1.trans hafter.2.1
  obtain ⟨hav, hvc⟩ := chordMean_between (rowEval a.rep α) (rowEval c.rep α)
    (k.threshold-a.threshold) (c.threshold-k.threshold) hac (sub_pos.mpr hab) (sub_pos.mpr hbc)
  have hv : 0 < v := ha.trans hav
  have hpre : ∀ q ∈ pre, q.rep i = 0 := fun q hq => hkeep q (by simp [hq])
  have hpost : ∀ q ∈ post, q.rep i = 0 := fun q hq => hkeep q (by simp [hq])
  have hakeep := hkeep a (by simp)
  have hckeep := hkeep c (by simp)
  have hak : rowEval a.rep β = rowEval a.rep α := rowEval_update_of_unused _ _ _ _ hakeep
  have hck : rowEval c.rep β = rowEval c.rep α := rowEval_update_of_unused _ _ _ _ hckeep
  have hkv : rowEval k.rep β = v := by simp [hkrep, β]
  have hnewgains : gainValues st β = pre.map (fun q => rowEval q.rep α) ++
      rowEval a.rep α :: v :: rowEval c.rep α :: post.map (fun q => rowEval q.rep α) := by
    simp only [gainValues, hknots, List.map_append, List.map_cons, hak, hck, hkv]
    rw [map_gains_update_of_unused α i v pre hpre, map_gains_update_of_unused α i v post hpost]
  have hfbase : ties st β ∧ increasingFrom 0 (gainValues st β) := by
    refine ⟨ties_update_columns st α i v (hhigh.1.2 st hst).1 hties, ?_⟩
    rw [hnewgains]
    exact increasingFrom_replace_internal _ _ _ _ _ _ _ hgain hav hvc
  have hfhead : headCompatible τ (curvature st β) := by
    apply (headCompatible_same_first τ st α β (by simp [β, htarget]) ?_).mpr
      (reversal_headCompatible τ (K+1) _ (hhigh.2 st hst))
    intro f fs hfs
    have hf : f ∈ pre ++ a::c::post := by
      cases pre with
      | nil => simp only [List.nil_append] at hknots; rw [hknots] at hfs; have h := (List.cons.inj hfs).1; simp [h]
      | cons p ps => simp only [List.cons_append] at hknots; rw [hknots] at hfs; have h := (List.cons.inj hfs).1; simp [← h]
    exact rowEval_update_of_unused f.rep α i v (hkeep f hf)
  have hz : (0 : F) ∈ (curvature st β).tail := by
    unfold curvature
    rw [hknots]
    apply internal_zero_of_chord β (β st.target) 0 0 pre post a k c hab hbc
    rw [hak, hck, hkv]
  have hfrev : reversalAtMost τ K (curvature st β) := by
    cases hcurv : curvature st β with
    | nil => simp [hcurv] at hz
    | cons d ds =>
      have hlen := curvature_length st β
      rw [hcurv] at hlen hfhead hz
      exact reversal_of_internal_zero τ K d ds hfhead (by simpa using hz) (by simp at hlen; omega)
  exact untouched_smoothing_escape D st α i v τ K hhigh hv hunused hall houtside hfbase hfrev



private theorem terminal_mean_untouched (D : Data n F) (st : Star n F) (α : Row n F)
    (τ : Ori) (K : Nat) (i : Fin n) (pre : List (Knot n F)) (a p k : Knot n F)
    (hst : st ∈ D.stars) (hhigh : fixedAt D τ (K+1) α)
    (hknots : st.knots = pre ++ [a,p,k]) (hkrep : k.rep = basisRow i)
    (hkeep : ∀ q ∈ pre ++ [a,p], q.rep i = 0) (htarget : st.target ≠ i)
    (hties : ∀ q ∈ st.knots, ∀ r ∈ q.sources, r i = q.rep i)
    (hap : a.threshold < p.threshold) (hpk : p.threshold < k.threshold)
    (hdepth : st.knots.length ≤ K+2)
    (houtside : ∀ s ∈ D.stars, s ≠ st → s.knots.length ≤ K+1)
    (hunused : unusedSourceOutside D st i)
    (hall : ∀ s ∈ D.stars, s ≠ st → s.knots ≠ [] → s.target ≠ i) :
    let v := terminalMean (rowEval a.rep α) (rowEval p.rep α)
      (p.threshold-a.threshold) (k.threshold-p.threshold)
    fixedAt D τ K (Function.update α i v) := by
  classical
  let v := terminalMean (rowEval a.rep α) (rowEval p.rep α)
    (p.threshold-a.threshold) (k.threshold-p.threshold)
  let β := Function.update α i v
  have hgain := (hhigh.1.2 st hst).2
  have hgains : gainValues st α = pre.map (fun q => rowEval q.rep α) ++
      [rowEval a.rep α, rowEval p.rep α, rowEval k.rep α] := by simp [gainValues, hknots]
  rw [hgains] at hgain
  have hinc := increasingFrom_all_lt 0 _ hgain
  have hp : 0 < rowEval p.rep α := hinc _ (by simp)
  have hafter := increasingFrom_after 0 (rowEval a.rep α)
    (pre.map (fun q => rowEval q.rep α)) [rowEval p.rep α, rowEval k.rep α] hgain
  have hapgain : rowEval a.rep α < rowEval p.rep α := hafter.1
  have hpv := terminalMean_above (rowEval a.rep α) (rowEval p.rep α)
    (p.threshold-a.threshold) (k.threshold-p.threshold) hapgain (sub_pos.mpr hap) (sub_pos.mpr hpk)
  have hv : 0 < v := hp.trans hpv
  have hpre : ∀ q ∈ pre, q.rep i = 0 := fun q hq => hkeep q (by simp [hq])
  have hakeep := hkeep a (by simp)
  have hpkeep := hkeep p (by simp)
  have hak : rowEval a.rep β = rowEval a.rep α := rowEval_update_of_unused _ _ _ _ hakeep
  have hpp : rowEval p.rep β = rowEval p.rep α := rowEval_update_of_unused _ _ _ _ hpkeep
  have hkv : rowEval k.rep β = v := by simp [hkrep, β]
  have hnewgains : gainValues st β = pre.map (fun q => rowEval q.rep α) ++
      [rowEval a.rep α, rowEval p.rep α, v] := by
    simp only [gainValues, hknots, List.map_append, List.map_cons, List.map_nil, hak, hpp, hkv]
    rw [map_gains_update_of_unused α i v pre hpre]
  have hfbase : ties st β ∧ increasingFrom 0 (gainValues st β) := by
    refine ⟨ties_update_columns st α i v (hhigh.1.2 st hst).1 hties, ?_⟩
    rw [hnewgains]
    exact increasingFrom_replace_terminal _ _ _ _ _ _ hgain hpv
  have hfhead : headCompatible τ (curvature st β) := by
    apply (headCompatible_same_first τ st α β (by simp [β, htarget]) ?_).mpr
      (reversal_headCompatible τ (K+1) _ (hhigh.2 st hst))
    intro f fs hfs
    have hf : f ∈ pre ++ [a,p] := by
      cases pre with
      | nil => simp only [List.nil_append] at hknots; rw [hknots] at hfs; have h := (List.cons.inj hfs).1; simp [h]
      | cons q qs => simp only [List.cons_append] at hknots; rw [hknots] at hfs; have h := (List.cons.inj hfs).1; simp [← h]
    exact rowEval_update_of_unused f.rep α i v (hkeep f hf)
  have hz : (0 : F) ∈ (curvature st β).tail := by
    unfold curvature
    rw [hknots]
    apply internal_zero_of_terminal β (β st.target) 0 0 pre a p k hap hpk
    rw [hak, hpp, hkv]
  have hfrev : reversalAtMost τ K (curvature st β) := by
    cases hcurv : curvature st β with
    | nil => simp [hcurv] at hz
    | cons d ds =>
      have hlen := curvature_length st β
      rw [hcurv] at hlen hfhead hz
      exact reversal_of_internal_zero τ K d ds hfhead (by simpa using hz) (by simp at hlen; omega)
  exact untouched_smoothing_escape D st α i v τ K hhigh hv hunused hall houtside hfbase hfrev



private lemma nonfirst_mem_internal_or_last
    {α : Type*}
    (first c : α)
    (tail : List α)
    (hc : c ∈ tail) :
    (∃ pre post p d,
      first :: tail = pre ++ p :: c :: d :: post)
      ∨
    (∃ pre p,
      first :: tail = pre ++ p :: [c]) := by
  induction tail generalizing first with
  | nil =>
      simp at hc
  | cons x xs ih =>
      simp only [List.mem_cons] at hc
      rcases hc with hcx | hcx
      · subst x
        cases xs with
        | nil =>
            right
            exact ⟨[], first, by simp⟩
        | cons d ds =>
            left
            exact ⟨[], ds, first, d, by simp⟩
      · rcases ih x hcx with hint | hlast
        · left
          rcases hint with ⟨pre, post, p, d, hdecomp⟩
          refine ⟨first :: pre, post, p, d, ?_⟩
          simpa using congrArg (fun ys => first :: ys) hdecomp
        · right
          rcases hlast with ⟨pre, p, hdecomp⟩
          refine ⟨first :: pre, p, ?_⟩
          simpa using congrArg (fun ys => first :: ys) hdecomp

private lemma nonfirst_mem_internal_or_last_two_predecessors
    {α : Type*}
    (first c : α)
    (tail : List α)
    (hc : c ∈ tail)
    (hlen : 3 ≤ (first :: tail).length) :
    (∃ pre post p d,
      first :: tail = pre ++ p :: c :: d :: post)
      ∨
    (∃ pre q p,
      first :: tail = pre ++ q :: p :: [c]) := by
  rcases nonfirst_mem_internal_or_last first c tail hc with hint | hlast
  · exact Or.inl hint
  · right
    rcases hlast with ⟨pre, p, hdecomp⟩
    have hpre : pre ≠ [] := by
      intro hnil
      subst pre
      simp at hdecomp
      rcases hdecomp with ⟨_, rfl⟩
      simp at hlen
    rcases split_last hpre with
      ⟨pre₀, q, hpreSplit⟩
    refine ⟨pre₀, q, p, ?_⟩
    rw [hdecomp, hpreSplit]
    simp

/-- A noninitial focal knot without an outside role admits a same-direction
    repair. This applies to both even and odd positions. -/
theorem critical_nonfirst_protected (D : Dataset n F) (st : StarSpec n F) (τ : Ori)
    (K : ℕ) (hK : 1 ≤ K) (f c : KnotClass n F) (tail : List (KnotClass n F))
    (hst : st ∈ D.stars) (hk : st.knots = f::tail)
    (hd : st.knots.length = K+2) (hqueries : st.queryCount = st.knots.length)
    (hQ : D.queryCount = fixedBudget K) (hh : D.FixedFits τ (K+1)) (hl : ¬D.FixedFits τ K)
    (hc : c ∈ tail) : KnotExternallyProtected D st c := by
  classical
  by_contra h
  have hnone : ¬ExternallyUsed D st c.rep := fun hx => h ⟨c.rep,c.rep_mem,hx⟩
  obtain ⟨α,hα⟩ := hh
  have hs : st.toStar ∈ D.toData.stars := List.mem_map.mpr ⟨st,hst,rfl⟩
  have htarget := (st.nonself c (by rw [hk]; exact List.mem_cons_of_mem _ hc) c.rep c.rep_mem).symm
  have hties := ordered_focal_tie_columns st hqueries c.rep
  have hsmall := ordered_outside_depth D st K hst hd hQ
  have hlst : st.toStar.knots.length ≤ K+2 := by simpa [StarSpec.toStar] using hd.le
  have hunused : unusedSourceOutside D.toData st.toStar c.rep := by
    intro t ht hne q hq
    have hrecord := ordered_representatives_recorded D t ht q hq
    have hzero (r : Row n F) (hr : r ∈ q.sources) : r c.rep = 0 := by
      by_contra hn
      obtain ⟨t',ht',hne',k,hk',hc'⟩ := ordered_source_used_outside D st c.rep
        ⟨t,ht,hne,q,hq,r,hr,hn⟩
      exact hnone ⟨t',ht',hne',Or.inr ⟨k,hk',hc'⟩⟩
    exact ⟨hzero _ hrecord,hzero⟩
  have htar : ∀ t ∈ D.toData.stars, t ≠ st.toStar → t.knots ≠ [] → t.target ≠ c.rep := by
    intro t ht hne hkn he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    have hune : u ≠ st := fun heq => hne (congrArg StarSpec.toStar heq)
    have huactive : u.knots ≠ [] := fun hn => hkn (by simp [StarSpec.toStar,hn])
    exact hnone ⟨u,hu,hune,Or.inl ⟨he.symm,huactive⟩⟩
  have hlen : 3 ≤ (f::tail).length := by rw [← hk,hd]; omega
  rcases nonfirst_mem_internal_or_last_two_predecessors f c tail hc hlen with
    ⟨pre,post,a,b,hform⟩ | ⟨pre,a,b,hform⟩
  · have hkn := hk.trans hform
    have hkeep := ordered_keep_selected st (pre++[a]) (b::post) c
      (by simpa [List.append_assoc] using hkn)
    have hp := pairwise_after pre (c::b::post) a (hkn ▸ st.threshold_strict)
    have hab := hp.1 c (by simp)
    have hbc := (List.pairwise_cons.mp hp.2).1 b (by simp)
    apply hl
    refine ⟨_,internal_chord_untouched D.toData st.toStar α τ K c.rep
      (pre.map KnotClass.toKnot) (post.map KnotClass.toKnot) a.toKnot c.toKnot b.toKnot
      hs hα (by simp [StarSpec.toStar,hkn]) rfl ?_ htarget hties hab hbc hlst hsmall hunused htar⟩
    simpa [List.map_append,List.map_cons,List.map_nil,List.append_assoc] using hkeep
  · have hkn : st.knots = pre ++ [a,b,c] := hk.trans hform
    have hkeep := ordered_keep_selected st (pre++[a,b]) [] c
      (by simpa [List.append_assoc] using hkn)
    have hp := pairwise_after pre [b,c] a (hkn ▸ st.threshold_strict)
    have hab := hp.1 b (by simp)
    have hbc := (List.pairwise_cons.mp hp.2).1 c (by simp)
    apply hl
    refine ⟨_,terminal_mean_untouched D.toData st.toStar α τ K c.rep
      (pre.map KnotClass.toKnot) a.toKnot b.toKnot c.toKnot
      hs hα (by simp [StarSpec.toStar,hkn]) rfl ?_ htarget hties hab hbc hlst hsmall hunused htar⟩
    simpa [List.map_append,List.map_cons,List.map_nil] using hkeep

end Kodd.OrderedReport
