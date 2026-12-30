import Kodd.OrderedLower
import Kodd.SourceForcing
import Kodd.HeadUpdate
import Kodd.SourceLists

set_option autoImplicit false

namespace Kodd.OrderedReport

variable {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

omit [IsStrictOrderedRing F] in
theorem ordered_outside_depth (D : Dataset n F)
    (st : StarSpec n F) (K : ℕ) (hst : st ∈ D.stars)
    (hdepth : st.knots.length = K+2) (hcount : D.queryCount = fixedBudget K) :
    ∀ s ∈ D.toData.stars, s ≠ st.toStar → s.knots.length ≤ K+1 := by
  intro s hs hne
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
  have hd := outside_depth_le_count D st u hst hu (fun h => hne (congrArg StarSpec.toStar h))
  have hc := star_depth_le_count st
  rw [hcount] at hd
  unfold fixedBudget at hd
  simp only [StarSpec.toStar,List.length_map]
  omega

theorem length_le_sum_positive (xs : List Nat) (h : ∀ x ∈ xs, 1 ≤ x) : xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem all_one_of_sum_eq_length (xs : List Nat) (h : ∀ x ∈ xs, 1 ≤ x)
    (hsum : xs.sum = xs.length) : ∀ x ∈ xs, x = 1 := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ha := h a (by simp)
    have htail := length_le_sum_positive as (fun x hx => h x (by simp [hx]))
    have haeq : a = 1 := by simp only [List.sum_cons, List.length_cons] at hsum; omega
    have hteq : as.sum = as.length := by simp only [List.sum_cons, List.length_cons] at hsum; omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact haeq
    · exact ih (fun y hy => h y (by simp [hy])) hteq x hx

omit [IsStrictOrderedRing F] in
theorem focal_singletons (st : StarSpec n F)
    (hcount : st.queryCount = st.knots.length) : ∀ k ∈ st.knots, k.sources = {k.rep} := by
  classical
  have hones := all_one_of_sum_eq_length (st.knots.map (fun k => k.sources.card))
    (by intro x hx; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; exact Finset.card_pos.mpr ⟨k.rep,k.rep_mem⟩)
    (by simpa [StarSpec.queryCount] using hcount)
  intro k hk
  have hcard : k.sources.card = 1 := hones _ (List.mem_map.mpr ⟨k, hk, rfl⟩)
  have hsub : ({k.rep} : Finset (Fin n)) ⊆ k.sources := Finset.singleton_subset_iff.mpr k.rep_mem
  exact (Finset.eq_of_subset_of_card_le hsub (by simp [hcard])).symm

omit [IsStrictOrderedRing F] in
theorem reps_nodup (st : StarSpec n F) :
    (st.knots.map KnotClass.rep).Nodup := by
  have hlemma : ∀ ks : List (KnotClass n F),
      ks.Pairwise (fun a b => Disjoint a.sources b.sources) →
        (ks.map KnotClass.rep).Nodup := by
    intro ks
    induction ks with
    | nil => simp
    | cons c cs ih =>
      intro hdis
      rw [List.pairwise_cons] at hdis
      apply List.Nodup.cons
      · intro hmem
        obtain ⟨d, hd, heq⟩ := List.mem_map.mp hmem
        have hrep : c.rep ∈ d.sources := heq ▸ d.rep_mem
        exact (Finset.disjoint_left.mp (hdis.1 d hd)) c.rep_mem hrep
      · exact ih hdis.2
  exact hlemma st.knots st.source_disjoint

theorem nodup_selected_not_mem {A : Type*} (pre post : List A) (x : A)
    (h : (pre ++ x::post).Nodup) : x ∉ pre ++ post := by
  rw [List.nodup_append'] at h
  intro hx
  rcases List.mem_append.mp hx with hx | hx
  · exact List.disjoint_left.mp h.2.2 hx (by simp)
  · exact (List.nodup_cons.mp h.2.1).1 hx

theorem pairwise_after {A : Type*} {R : A → A → Prop} (pre xs : List A) (a : A)
    (h : (pre ++ a::xs).Pairwise R) : (∀ x ∈ xs, R a x) ∧ xs.Pairwise R := by
  induction pre with
  | nil => exact List.pairwise_cons.mp h
  | cons p ps ih => exact ih (List.pairwise_cons.mp h).2

omit [IsStrictOrderedRing F] in
theorem ordered_representatives_recorded (D : Dataset n F) :
    ∀ s ∈ (Dataset.toData D).stars, ∀ k ∈ s.knots, k.rep ∈ k.sources := by
  intro s hs k hk
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hs
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hk
  exact List.mem_map.mpr ⟨q.rep, Finset.mem_toList.mpr q.rep_mem, rfl⟩

omit [IsStrictOrderedRing F] in
theorem ordered_focal_tie_columns (st : StarSpec n F)
    (hcount : st.queryCount = st.knots.length) (i : Fin n) :
    ∀ k ∈ (StarSpec.toStar st).knots, ∀ c ∈ k.sources, c i = k.rep i := by
  classical
  intro k hk c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
  have hsingle := focal_singletons st hcount q hq
  have heq : c = basisRow q.rep := by simpa [KnotClass.toKnot, hsingle] using hc
  exact congrFun heq i

omit [IsStrictOrderedRing F] in
theorem ordered_focal_target_column (st : StarSpec n F) :
    ∀ k ∈ (StarSpec.toStar st).knots, k.rep st.target = 0 := by
  intro k hk
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
  have hn := st.nonself q hq q.rep q.rep_mem
  simp [KnotClass.toKnot, basisRow, Ne.symm hn]

omit [IsStrictOrderedRing F] in
theorem ordered_source_used_outside (D : Dataset n F)
    (st : StarSpec n F) (i : Fin n)
    (h : actualSourceUsedOutside (Dataset.toData D) (StarSpec.toStar st) i) :
    ∃ u ∈ D.stars, u ≠ st ∧ ∃ k ∈ u.knots, i ∈ k.sources := by
  obtain ⟨s, hs, hne, q, hq, c, hc, hnonzero⟩ := h
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
  have hij : i = j := by
    by_contra hn
    simp [basisRow, hn] at hnonzero
  subst j
  exact ⟨u, hu, fun heq => hne (congrArg StarSpec.toStar heq), k, hk, Finset.mem_toList.mp hj⟩

omit [IsStrictOrderedRing F] in
theorem ordered_keep_selected (st : StarSpec n F)
    (pre post : List (KnotClass n F)) (k : KnotClass n F)
    (hknots : st.knots = pre ++ k::post) :
    ∀ q ∈ (pre ++ post).map KnotClass.toKnot, q.rep k.rep = 0 := by
  have hnod := reps_nodup st
  rw [hknots, List.map_append, List.map_cons] at hnod
  have hnot := nodup_selected_not_mem (pre.map KnotClass.rep)
    (post.map KnotClass.rep) k.rep hnod
  intro q hq
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
  have hneq : k.rep ≠ u.rep := by
    intro heq
    apply hnot
    have hmem := List.mem_map.mpr ⟨u, hu, heq.symm⟩
    simpa only [List.map_append] using hmem
  simp [KnotClass.toKnot, basisRow, hneq]

theorem ordered_odd_internal_source_forced (D : Dataset n F)
    (st : StarSpec n F) (τ : Ori) (K r : Nat)
    (pre post : List (KnotClass n F)) (a k c : KnotClass n F)
    (hst : st ∈ D.stars)
    (hhigh : D.FixedFits τ (K+1))
    (hnot : ¬D.FixedFits τ K)
    (hcount : D.queryCount = fixedBudget K)
    (hknots : st.knots = pre ++ a::k::c::post) (hpre : pre.length = 2*r+1)
    (hdepth : st.knots.length = K+2) (hqueries : st.queryCount = st.knots.length) :
    ∃ u ∈ D.stars, u ≠ st ∧ ∃ q ∈ u.knots, k.rep ∈ q.sources := by
  obtain ⟨α, hα⟩ := hhigh
  have hcanonical : (StarSpec.toStar st).knots = pre.map KnotClass.toKnot ++
      KnotClass.toKnot a :: KnotClass.toKnot k :: KnotClass.toKnot c :: post.map KnotClass.toKnot := by
    simp [StarSpec.toStar, hknots]
  have hkeep := ordered_keep_selected st (pre ++ [a]) (c::post) k
    (by simpa only [List.append_assoc, List.singleton_append] using hknots)
  have hpair := pairwise_after pre (k::c::post) a (hknots ▸ st.threshold_strict)
  have hab : a.threshold < k.threshold := hpair.1 k (by simp)
  have hbc : k.threshold < c.threshold := (List.pairwise_cons.mp hpair.2).1 c (by simp)
  have htarget : st.target ≠ k.rep :=
    (st.nonself k (by simp [hknots]) k.rep k.rep_mem).symm
  have hforce := odd_internal_source_forced (Dataset.toData D) (StarSpec.toStar st) α τ K r k.rep
    (pre.map KnotClass.toKnot) (post.map KnotClass.toKnot) (KnotClass.toKnot a) (KnotClass.toKnot k) (KnotClass.toKnot c)
    (List.mem_map.mpr ⟨st, hst, rfl⟩) hα hnot (ordered_representatives_recorded D)
    hcanonical (by simpa using hpre) rfl
    (by simpa [List.map_append, List.map_cons, List.map_map, Function.comp_def, List.append_assoc] using hkeep)
    htarget (ordered_focal_tie_columns st hqueries k.rep) hab hbc
    (by simpa [StarSpec.toStar] using hdepth)
    (ordered_outside_depth D st K hst hdepth hcount)
  exact ordered_source_used_outside D st k.rep hforce

theorem ordered_odd_terminal_source_forced (D : Dataset n F)
    (st : StarSpec n F) (τ : Ori) (K r : Nat)
    (pre : List (KnotClass n F)) (a p k : KnotClass n F)
    (hst : st ∈ D.stars)
    (hhigh : D.FixedFits τ (K+1))
    (hnot : ¬D.FixedFits τ K)
    (hcount : D.queryCount = fixedBudget K)
    (hknots : st.knots = pre ++ [a,p,k]) (hpre : pre.length = 2*r)
    (hdepth : st.knots.length = K+2) (hqueries : st.queryCount = st.knots.length) :
    ∃ u ∈ D.stars, u ≠ st ∧ ∃ q ∈ u.knots, k.rep ∈ q.sources := by
  obtain ⟨α, hα⟩ := hhigh
  have hcanonical : (StarSpec.toStar st).knots = pre.map KnotClass.toKnot ++
      [KnotClass.toKnot a, KnotClass.toKnot p, KnotClass.toKnot k] := by simp [StarSpec.toStar, hknots]
  have hkeep := ordered_keep_selected st (pre ++ [a,p]) [] k
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hknots)
  have hpair := pairwise_after pre [p,k] a (hknots ▸ st.threshold_strict)
  have hap : a.threshold < p.threshold := hpair.1 p (by simp)
  have hpk : p.threshold < k.threshold := (List.pairwise_cons.mp hpair.2).1 k (by simp)
  have htarget : st.target ≠ k.rep :=
    (st.nonself k (by simp [hknots]) k.rep k.rep_mem).symm
  have hforce := odd_terminal_source_forced (Dataset.toData D) (StarSpec.toStar st) α τ K r k.rep
    (pre.map KnotClass.toKnot) (KnotClass.toKnot a) (KnotClass.toKnot p) (KnotClass.toKnot k)
    (List.mem_map.mpr ⟨st, hst, rfl⟩) hα hnot (ordered_representatives_recorded D)
    hcanonical (by simpa using hpre) rfl
    (by simpa [List.map_append, List.map_cons, List.map_map, Function.comp_def] using hkeep)
    htarget (ordered_focal_tie_columns st hqueries k.rep) hap hpk
    (by simpa [StarSpec.toStar] using hdepth)
    (ordered_outside_depth D st K hst hdepth hcount)
  exact ordered_source_used_outside D st k.rep hforce

theorem ordered_head_source_pair_forced (D : Dataset n F)
    (st : StarSpec n F) (τ : Ori) (K : Nat)
    (f s : KnotClass n F) (ks : List (KnotClass n F))
    (hst : st ∈ D.stars)
    (hhigh : D.FixedFits τ (K+1))
    (hnot : ¬D.FixedFits τ K)
    (hcount : D.queryCount = fixedBudget K)
    (hknots : st.knots = f::s::ks) (hdepth : st.knots.length = K+2)
    (hqueries : st.queryCount = st.knots.length) :
    (∃ u ∈ D.stars, u ≠ st ∧ ∃ q ∈ u.knots, f.rep ∈ q.sources) ∨
    (∃ u ∈ D.stars, u ≠ st ∧ ∃ q ∈ u.knots, st.target ∈ q.sources) := by
  obtain ⟨α, hα⟩ := hhigh
  have hcanonical : (StarSpec.toStar st).knots = KnotClass.toKnot f :: KnotClass.toKnot s ::
      ks.map KnotClass.toKnot := by simp [StarSpec.toStar, hknots]
  have hkeep := ordered_keep_selected st [] (s::ks) f hknots
  have htarget : st.target ≠ f.rep :=
    (st.nonself f (by simp [hknots]) f.rep f.rep_mem).symm
  have hbs : f.threshold < s.threshold :=
    (List.pairwise_cons.mp (hknots ▸ st.threshold_strict)).1 s (by simp)
  have hforce := head_source_pair_forced (Dataset.toData D) (StarSpec.toStar st) α τ K f.rep
    (KnotClass.toKnot f) (KnotClass.toKnot s) (ks.map KnotClass.toKnot)
    (List.mem_map.mpr ⟨st, hst, rfl⟩) hα hnot (ordered_representatives_recorded D)
    hcanonical rfl (by simpa using hkeep) htarget (ordered_focal_target_column st)
    (ordered_focal_tie_columns st hqueries f.rep)
    (ordered_focal_tie_columns st hqueries st.target) f.threshold_pos hbs
    (by simpa [StarSpec.toStar] using hdepth)
    (ordered_outside_depth D st K hst hdepth hcount)
  exact hforce.imp (ordered_source_used_outside D st f.rep)
    (ordered_source_used_outside D st st.target)


/-- The full list of nonfirst odd focal sources is forced, not a chosen
    isolated endpoint. This is the source-slot saturation input of R149–R152. -/
theorem ordered_everyOther_source_forced (D : Dataset n F)
    (st : StarSpec n F) (τ : Ori) (K : Nat)
    (hst : st ∈ D.stars)
    (hhigh : D.FixedFits τ (K+1))
    (hnot : ¬D.FixedFits τ K)
    (hcount : D.queryCount = fixedBudget K)
    (hdepth : st.knots.length = K+2) (hqueries : st.queryCount = st.knots.length) :
    ∀ (tail : List (KnotClass n F))
      (pre : List (KnotClass n F)) (r : Nat)
      (a p : KnotClass n F),
      st.knots = pre ++ a::p::tail → pre.length = 2*r →
      ∀ k ∈ everyOther tail,
        ∃ u ∈ D.stars, u ≠ st ∧ ∃ q ∈ u.knots, k.rep ∈ q.sources
  | [], _, _, _, _, _, _, k, hk => by simp [everyOther] at hk
  | [k], pre, r, a, p, hknots, hpre, q, hq => by
    have heq : q = k := by simpa [everyOther] using hq
    subst q
    exact ordered_odd_terminal_source_forced D st τ K r pre a p k hst hhigh hnot
      hcount hknots hpre hdepth hqueries
  | k::c::tail, pre, r, a, p, hknots, hpre, q, hq => by
    rcases List.mem_cons.mp hq with hq | hq
    · subst q
      apply ordered_odd_internal_source_forced D st τ K r (pre ++ [a]) tail p k c
        hst hhigh hnot hcount
      · simpa only [List.append_assoc, List.singleton_append] using hknots
      · simp only [List.length_append, List.length_singleton, hpre]
      · exact hdepth
      · exact hqueries
    · apply ordered_everyOther_source_forced D st τ K hst hhigh hnot hcount hdepth hqueries
        tail (pre ++ [a,p]) (r+1) k c
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hknots
      · simp only [List.length_append, List.length_cons, List.length_nil, hpre]
        omega
      · exact hq



end Kodd.OrderedReport
