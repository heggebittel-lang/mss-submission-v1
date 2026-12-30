import Kodd.OrderedCompressionSlopes

set_option autoImplicit false

namespace Kodd.OrderedReport

variable {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-! The shared-gain assignment uses the interpolation and invariants of
    CurvatureMod.S02 and Kodd.ArbitraryCompression over the report field. -/

def PositiveAssignment {n : Nat} (α : Fin n → F) : Prop :=
  ∀ i, 0 < α i

def TieConsistent {n : Nat} (α : Fin n → F) (st : StarSpec n F) : Prop :=
  ∀ c ∈ st.knots, ∀ i ∈ c.sources, α i = α c.rep

def StrictGainOrder {n : Nat} (α : Fin n → F) (st : StarSpec n F) : Prop :=
  List.Pairwise (fun x y : F => x < y)
    (st.knots.map (fun c => α c.rep))

def BaseFeasible {n : Nat} (D : Dataset n F) (α : Fin n → F) : Prop :=
  PositiveAssignment α ∧
  (∀ st ∈ D.stars, TieConsistent α st) ∧
  (∀ st ∈ D.stars, StrictGainOrder α st)

def secantTail {n : Nat}
    (α : Fin n → F) (prevB prevβ : F) :
    List (KnotClass n F) → List F
  | [] => []
  | k :: ks =>
      ((α k.rep - prevβ) / (k.threshold - prevB)) ::
        secantTail α k.threshold (α k.rep) ks

def positiveSecants {n : Nat}
    (α : Fin n → F) (st : StarSpec n F) : List F :=
  match st.knots with
  | [] => []
  | k :: ks =>
      (α k.rep / k.threshold) ::
        secantTail α k.threshold (α k.rep) ks

/-- `[d₁,...,d_m]`, with `s₀ = α_target`. -/
def curvatureDiffs {n : Nat}
    (α : Fin n → F) (st : StarSpec n F) : List F :=
  differences (α st.target) (positiveSecants α st)

omit [IsStrictOrderedRing F] in
private lemma paperAssignPairs_eq_base_of_outside
    {n : Nat}
    (α : Fin n → F)
    (target : Fin n)
    (targetVal : F)
    (ps : List (KnotClass n F × F))
    (j : Fin n)
    (hout : ∀ p ∈ ps, j ∉ p.1.sources) :
    paperAssignPairs α target targetVal ps j =
      if j = target then targetVal else α j := by
  induction ps with
  | nil =>
      rfl
  | cons p ps ih =>
      have hp : j ∉ p.1.sources :=
        hout p (by simp)
      have htail :
          ∀ q ∈ ps, j ∉ q.1.sources := by
        intro q hq
        exact hout q (by simp [hq])
      simp [paperAssignPairs, hp, ih htail]

omit [IsStrictOrderedRing F] in
private lemma paperAssignPairs_at_source
    {n : Nat}
    (α : Fin n → F)
    (target : Fin n)
    (targetVal : F)
    (ps : List (KnotClass n F × F))
    (hdis :
      List.Pairwise
        (fun p q : KnotClass n F × F =>
          Disjoint p.1.sources q.1.sources)
        ps)
    (p : KnotClass n F × F)
    (hp : p ∈ ps)
    (i : Fin n)
    (hi : i ∈ p.1.sources) :
    paperAssignPairs α target targetVal ps i = p.2 := by
  induction ps with
  | nil =>
      simp at hp
  | cons q qs ih =>
      rw [List.pairwise_cons] at hdis
      simp only [List.mem_cons] at hp
      rcases hp with hp | hp
      · subst p
        simp [paperAssignPairs, hi]
      · have hiq : i ∉ q.1.sources := by
          intro hiq
          have hd :
              Disjoint q.1.sources p.1.sources :=
            hdis.1 p hp
          exact
            (Finset.disjoint_left.mp hd)
              hiq hi
        simp [paperAssignPairs, hiq]
        exact ih hdis.2 hp

omit [IsStrictOrderedRing F] in
private lemma paperAssignPairs_at_rep
    {n : Nat}
    (α : Fin n → F)
    (target : Fin n)
    (targetVal : F)
    (ps : List (KnotClass n F × F))
    (hdis :
      List.Pairwise
        (fun p q : KnotClass n F × F =>
          Disjoint p.1.sources q.1.sources)
        ps)
    (p : KnotClass n F × F)
    (hp : p ∈ ps) :
    paperAssignPairs α target targetVal ps p.1.rep = p.2 := by
  exact
    paperAssignPairs_at_source
      α target targetVal ps hdis
      p hp p.1.rep p.1.rep_mem

omit [IsStrictOrderedRing F] in
private lemma paperAssignPairs_at_target
    {n : Nat}
    (α : Fin n → F)
    (st : StarSpec n F)
    (targetVal : F)
    (ps : List (KnotClass n F × F))
    (hfst : ps.map Prod.fst = st.knots) :
    paperAssignPairs α st.target targetVal ps st.target =
      targetVal := by
  have hout :
      ∀ p ∈ ps, st.target ∉ p.1.sources := by
    intro p hp hmem
    have hpKnot : p.1 ∈ st.knots := by
      rw [← hfst]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    exact
      (st.nonself
        p.1 hpKnot st.target hmem)
        rfl
  rw [paperAssignPairs_eq_base_of_outside
      α st.target targetVal ps st.target hout]
  simp

omit [IsStrictOrderedRing F] in
private lemma pairwise_sources_of_fst_eq
    {n : Nat}
    (st : StarSpec n F)
    (ps : List (KnotClass n F × F))
    (hfst : ps.map Prod.fst = st.knots) :
    List.Pairwise
      (fun p q : KnotClass n F × F =>
        Disjoint p.1.sources q.1.sources)
      ps := by
  have h := st.source_disjoint
  rw [← hfst] at h
  simpa [List.pairwise_map] using h

omit [IsStrictOrderedRing F] in
private lemma paperAssignPairs_positive
    {n : Nat}
    (α : Fin n → F)
    (target : Fin n)
    (targetVal : F)
    (ps : List (KnotClass n F × F))
    (hα : PositiveAssignment α)
    (htarget : 0 < targetVal)
    (hvals : ∀ p ∈ ps, 0 < p.2) :
    PositiveAssignment
      (paperAssignPairs α target targetVal ps) := by
  intro j
  induction ps with
  | nil =>
      by_cases h : j = target
      · simp [paperAssignPairs, h, htarget]
      · simpa [paperAssignPairs, h] using hα j
  | cons p ps ih =>
      by_cases hj : j ∈ p.1.sources
      · have hp : 0 < p.2 :=
          hvals p (by simp)
        simp [paperAssignPairs, hj, hp]
      · have htail :
            ∀ q ∈ ps, 0 < q.2 := by
          intro q hq
          exact hvals q (by simp [hq])
        simpa [paperAssignPairs, hj] using ih htail

omit [IsStrictOrderedRing F] in
private lemma paperAssignPairs_tie_focal
    {n : Nat}
    (α : Fin n → F)
    (st : StarSpec n F)
    (targetVal : F)
    (ps : List (KnotClass n F × F))
    (hfst : ps.map Prod.fst = st.knots) :
    TieConsistent
      (paperAssignPairs α st.target targetVal ps)
      st := by
  have hdis := pairwise_sources_of_fst_eq st ps hfst
  intro c hc i hi
  have hpair :
      ∃ p ∈ ps, p.1 = c := by
    have hc' : c ∈ ps.map Prod.fst := by
      simpa [hfst] using hc
    rcases List.mem_map.mp hc' with
      ⟨p, hp, heq⟩
    exact ⟨p, hp, heq⟩
  rcases hpair with ⟨p, hp, rfl⟩
  rw [
    paperAssignPairs_at_source
      α st.target targetVal ps hdis
      p hp i hi,
    paperAssignPairs_at_rep
      α st.target targetVal ps hdis
      p hp
  ]

omit [IsStrictOrderedRing F] in
private lemma paperAssignPairs_strict_focal
    {n : Nat}
    (α : Fin n → F)
    (st : StarSpec n F)
    (targetVal : F)
    (ps : List (KnotClass n F × F))
    (hfst : ps.map Prod.fst = st.knots)
    (hvals :
      List.Pairwise
        (fun p q : KnotClass n F × F =>
          p.2 < q.2)
        ps) :
    StrictGainOrder
      (paperAssignPairs α st.target targetVal ps)
      st := by
  have hdis := pairwise_sources_of_fst_eq st ps hfst
  unfold StrictGainOrder
  rw [← hfst]
  rw [List.map_map]
  rw [List.pairwise_map]
  apply hvals.imp_of_mem
  intro p q hp hq hpq
  change
    paperAssignPairs
        α st.target targetVal ps p.1.rep
      <
    paperAssignPairs
        α st.target targetVal ps q.1.rep
  rw [
    paperAssignPairs_at_rep
      α st.target targetVal ps hdis p hp,
    paperAssignPairs_at_rep
      α st.target targetVal ps hdis q hq
  ]
  exact hpq

omit [IsStrictOrderedRing F] in
private lemma paperAssignPairs_eq_of_externallyUsed
    {n : Nat}
    (D : Dataset n F)
    (α : Fin n → F)
    (st : StarSpec n F)
    (targetVal : F)
    (ps : List (KnotClass n F × F))
    (hfst : ps.map Prod.fst = st.knots)
    (hret :
      ∀ p ∈ ps,
        KnotExternallyProtected D st p.1 →
          p.2 = α p.1.rep)
    (htargetKeep :
      ExternallyUsed D st st.target →
        targetVal = α st.target)
    (htie : TieConsistent α st)
    (j : Fin n)
    (hj : ExternallyUsed D st j) :
    paperAssignPairs α st.target targetVal ps j = α j := by
  have hdis := pairwise_sources_of_fst_eq st ps hfst
  by_cases hmem :
      ∃ p ∈ ps, j ∈ p.1.sources
  · rcases hmem with ⟨p, hp, hjp⟩
    have hpKnot : p.1 ∈ st.knots := by
      rw [← hfst]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    have hpProt :
        KnotExternallyProtected D st p.1 :=
      ⟨j, hjp, hj⟩
    have hv := hret p hp hpProt
    have hjtie := htie p.1 hpKnot j hjp
    calc
      paperAssignPairs α st.target targetVal ps j
          = p.2 :=
        paperAssignPairs_at_source
          α st.target targetVal ps hdis
          p hp j hjp
      _ = α p.1.rep := hv
      _ = α j := hjtie.symm
  · have hout :
        ∀ p ∈ ps, j ∉ p.1.sources := by
      intro p hp hjp
      exact hmem ⟨p, hp, hjp⟩
    rw [paperAssignPairs_eq_base_of_outside
      α st.target targetVal ps j hout]
    by_cases hjt : j = st.target
    · subst j
      simp [htargetKeep hj]
    · simp [hjt]

omit [IsStrictOrderedRing F] in
lemma paperAssignPairs_baseFeasible
    {n : Nat}
    (D : Dataset n F)
    (α : Fin n → F)
    (st : StarSpec n F)
    (targetVal : F)
    (ps : List (KnotClass n F × F))
    (hst : st ∈ D.stars)
    (hfst : ps.map Prod.fst = st.knots)
    (hvalsPos : ∀ p ∈ ps, 0 < p.2)
    (hvalsOrder :
      List.Pairwise
        (fun p q : KnotClass n F × F =>
          p.2 < q.2)
        ps)
    (hret :
      ∀ p ∈ ps,
        KnotExternallyProtected D st p.1 →
          p.2 = α p.1.rep)
    (htargetPos : 0 < targetVal)
    (htargetKeep :
      ExternallyUsed D st st.target →
        targetVal = α st.target)
    (hbase : BaseFeasible D α) :
    BaseFeasible
      D
      (paperAssignPairs α st.target targetVal ps) := by
  let α' := paperAssignPairs α st.target targetVal ps
  have hpos : PositiveAssignment α' :=
    paperAssignPairs_positive
      α st.target targetVal ps
      hbase.1 htargetPos hvalsPos
  have htieF : TieConsistent α' st :=
    paperAssignPairs_tie_focal
      α st targetVal ps hfst
  have horderF : StrictGainOrder α' st :=
    paperAssignPairs_strict_focal
      α st targetVal ps hfst hvalsOrder
  refine ⟨hpos, ?_, ?_⟩
  · intro t ht
    by_cases hts : t = st
    · subst t
      exact htieF
    · intro c hc i hi
      have hiUse : ExternallyUsed D st i := by
        refine ⟨t, ht, hts, ?_⟩
        exact Or.inr ⟨c, hc, hi⟩
      have hrepUse : ExternallyUsed D st c.rep := by
        refine ⟨t, ht, hts, ?_⟩
        exact Or.inr ⟨c, hc, c.rep_mem⟩
      rw [
        paperAssignPairs_eq_of_externallyUsed
          D α st targetVal ps hfst hret
          htargetKeep (hbase.2.1 st hst)
          i hiUse,
        paperAssignPairs_eq_of_externallyUsed
          D α st targetVal ps hfst hret
          htargetKeep (hbase.2.1 st hst)
          c.rep hrepUse
      ]
      exact hbase.2.1 t ht c hc i hi
  · intro t ht
    by_cases hts : t = st
    · subst t
      exact horderF
    · unfold StrictGainOrder
      rw [List.pairwise_map]
      have hold :
          List.Pairwise
            (fun a b : KnotClass n F =>
              α a.rep < α b.rep)
            t.knots := by
        simpa [StrictGainOrder, List.pairwise_map]
          using hbase.2.2 t ht
      apply hold.imp_of_mem
      intro a b ha hb hab
      have haUse : ExternallyUsed D st a.rep := by
        refine ⟨t, ht, hts, ?_⟩
        exact Or.inr ⟨a, ha, a.rep_mem⟩
      have hbUse : ExternallyUsed D st b.rep := by
        refine ⟨t, ht, hts, ?_⟩
        exact Or.inr ⟨b, hb, b.rep_mem⟩
      rw [
        paperAssignPairs_eq_of_externallyUsed
          D α st targetVal ps hfst hret
          htargetKeep (hbase.2.1 st hst)
          a.rep haUse,
        paperAssignPairs_eq_of_externallyUsed
          D α st targetVal ps hfst hret
          htargetKeep (hbase.2.1 st hst)
          b.rep hbUse
      ]
      exact hab

omit [IsStrictOrderedRing F] in
private lemma secantTail_eq_secantsFromPairs
    {n : Nat}
    (γ : Fin n → F)
    (b₀ β₀ : F)
    (ps : List (KnotClass n F × F))
    (hrep : ∀ p ∈ ps, γ p.1.rep = p.2) :
    secantTail γ b₀ β₀ (ps.map Prod.fst) =
      secantsFromPairs b₀ β₀ ps := by
  induction ps generalizing b₀ β₀ with
  | nil =>
      rfl
  | cons p ps ih =>
      have hp := hrep p (by simp)
      have htail :
          ∀ q ∈ ps, γ q.1.rep = q.2 := by
        intro q hq
        exact hrep q (by simp [hq])
      simp only [List.map_cons, secantTail, secantsFromPairs]
      rw [hp]
      exact congrArg
        (fun xs =>
          ((p.2 - β₀) /
            (p.1.threshold - b₀)) :: xs)
        (ih p.1.threshold p.2 htail)

omit [IsStrictOrderedRing F] in
private lemma paperAssignPairs_positiveSecants_eq
    {n : Nat}
    (α : Fin n → F)
    (st : StarSpec n F)
    (targetVal : F)
    (ps : List (KnotClass n F × F))
    (hfst : ps.map Prod.fst = st.knots) :
    positiveSecants
        (paperAssignPairs α st.target targetVal ps)
        st
      =
    secantsFromPairs 0 0 ps := by
  have hdis := pairwise_sources_of_fst_eq st ps hfst
  have hrep :
      ∀ p ∈ ps,
        paperAssignPairs
            α st.target targetVal ps p.1.rep
          =
        p.2 := by
    intro p hp
    exact
      paperAssignPairs_at_rep
        α st.target targetVal ps hdis p hp
  cases ps with
  | nil =>
      have hnil : st.knots = [] := by
        simpa using hfst.symm
      simp [positiveSecants, hnil, secantsFromPairs]
  | cons p ps =>
      have hknots :
          st.knots = p.1 :: ps.map Prod.fst := by
        simpa using hfst.symm
      have hp :
          paperAssignPairs
              α st.target targetVal (p :: ps) p.1.rep
            =
          p.2 :=
        hrep p (by simp)
      have htail :
          ∀ q ∈ ps,
            paperAssignPairs
                α st.target targetVal (p :: ps) q.1.rep
              =
            q.2 := by
        intro q hq
        exact hrep q (by simp [hq])
      unfold positiveSecants
      rw [hknots]
      simp only
      rw [hp]
      have hs :=
        secantTail_eq_secantsFromPairs
          (paperAssignPairs
            α st.target targetVal (p :: ps))
          p.1.threshold p.2 ps htail
      simpa [secantsFromPairs] using
        congrArg
          (fun xs => p.2 / p.1.threshold :: xs)
          hs

omit [IsStrictOrderedRing F] in
lemma paperAssignPairs_curvatureDiffs_eq
    {n : Nat}
    (α : Fin n → F)
    (st : StarSpec n F)
    (targetVal : F)
    (ps : List (KnotClass n F × F))
    (hfst : ps.map Prod.fst = st.knots) :
    curvatureDiffs
        (paperAssignPairs α st.target targetVal ps)
        st
      =
    differences targetVal
      (secantsFromPairs 0 0 ps) := by
  unfold curvatureDiffs
  rw [paperAssignPairs_at_target
      α st targetVal ps hfst]
  rw [paperAssignPairs_positiveSecants_eq
      α st targetVal ps hfst]

omit [IsStrictOrderedRing F] in
private lemma secantTail_congr_on_reps
    {n : Nat}
    (γ δ : Fin n → F)
    (b₀ β₀ : F)
    (ks : List (KnotClass n F))
    (hrep : ∀ c ∈ ks, γ c.rep = δ c.rep) :
    secantTail γ b₀ β₀ ks =
      secantTail δ b₀ β₀ ks := by
  induction ks generalizing b₀ β₀ with
  | nil =>
      rfl
  | cons c cs ih =>
      have hc : γ c.rep = δ c.rep :=
        hrep c (by simp)
      have htail :
          ∀ d ∈ cs, γ d.rep = δ d.rep := by
        intro d hd
        exact hrep d (by simp [hd])
      simp only [secantTail]
      rw [hc]
      exact congrArg
        (fun xs =>
          ((δ c.rep - β₀) /
            (c.threshold - b₀)) :: xs)
        (ih c.threshold (δ c.rep) htail)

omit [IsStrictOrderedRing F] in
lemma positiveSecants_congr_on_reps
    {n : Nat}
    (γ δ : Fin n → F)
    (st : StarSpec n F)
    (hrep : ∀ c ∈ st.knots, γ c.rep = δ c.rep) :
    positiveSecants γ st = positiveSecants δ st := by
  cases hk : st.knots with
  | nil =>
      simp [positiveSecants, hk]
  | cons c cs =>
      have hc : γ c.rep = δ c.rep :=
        hrep c (by rw [hk]; simp)
      have htail :
          ∀ d ∈ cs, γ d.rep = δ d.rep := by
        intro d hd
        exact hrep d (by rw [hk]; simp [hd])
      unfold positiveSecants
      rw [hk]
      simp only
      rw [hc]
      have hs :=
        secantTail_congr_on_reps
          γ δ c.threshold (δ c.rep) cs htail
      simpa using
        congrArg
          (fun xs => δ c.rep / c.threshold :: xs)
          hs

omit [IsStrictOrderedRing F] in
lemma paperAssignPairs_other_curvatureDiffs
    {n : Nat}
    (D : Dataset n F)
    (α : Fin n → F)
    (st : StarSpec n F)
    (targetVal : F)
    (ps : List (KnotClass n F × F))
    (hst : st ∈ D.stars)
    (hfst : ps.map Prod.fst = st.knots)
    (hret :
      ∀ p ∈ ps,
        KnotExternallyProtected D st p.1 →
          p.2 = α p.1.rep)
    (htargetKeep :
      ExternallyUsed D st st.target →
        targetVal = α st.target)
    (hbase : BaseFeasible D α) :
    ∀ t ∈ D.stars,
      t ≠ st →
      curvatureDiffs
          (paperAssignPairs α st.target targetVal ps)
          t
        =
      curvatureDiffs α t := by
  intro t ht hne
  by_cases hnil : t.knots = []
  · simp [curvatureDiffs, positiveSecants, hnil, differences]
  · have htargetUse :
        ExternallyUsed D st t.target := by
      refine ⟨t, ht, hne, ?_⟩
      exact Or.inl ⟨rfl, hnil⟩
    have htargetEq :=
      paperAssignPairs_eq_of_externallyUsed
        D α st targetVal ps hfst hret
        htargetKeep (hbase.2.1 st hst)
        t.target htargetUse
    have hrepEq :
        ∀ c ∈ t.knots,
          paperAssignPairs
              α st.target targetVal ps c.rep
            =
          α c.rep := by
      intro c hc
      have huse : ExternallyUsed D st c.rep := by
        refine ⟨t, ht, hne, ?_⟩
        exact Or.inr ⟨c, hc, c.rep_mem⟩
      exact
        paperAssignPairs_eq_of_externallyUsed
          D α st targetVal ps hfst hret
          htargetKeep (hbase.2.1 st hst)
          c.rep huse
    have hsec :=
      positiveSecants_congr_on_reps
        (paperAssignPairs α st.target targetVal ps)
        α t hrepEq
    unfold curvatureDiffs
    rw [htargetEq, hsec]

private theorem differences_reversal (τ : Ori) (prev lead : F) (rest : List F)
    (hcompat : compatibleEntry (lead-prev) τ) :
    reversalAtMost τ (nonzeroSigns (differences lead rest)).length
      (differences prev (lead::rest)) :=
  (reversal_cons_tail_iff τ _ _ _).mpr
    ⟨hcompat,switchCount_go_le_length τ _⟩

noncomputable def protectionCapacity (D : Dataset n F) (st : StarSpec n F) : Nat :=
  targetExternalBit D st+externallyProtectedCount D st

/-- Exact invariants of a simultaneous focal interpolation. Every source in
    a protected tie bucket stays fixed, not only its representative. -/
structure FocalCompression (D : Dataset n F) (st : StarSpec n F) (α β : Fin n → F)
    (τ : Ori) : Prop where
  base : BaseFeasible D β
  keep_used : ∀ i, ExternallyUsed D st i → β i = α i
  keep_protected : ∀ k ∈ st.knots, KnotExternallyProtected D st k → ∀ i ∈ k.sources, β i = α i
  outside_secants : ∀ u ∈ D.stars, u ≠ st → positiveSecants β u = positiveSecants α u
  outside_curvature : ∀ u ∈ D.stars, u ≠ st → curvatureDiffs β u = curvatureDiffs α u
  reversal : reversalAtMost τ (protectionCapacity D st-1) (curvatureDiffs β st)

omit [IsStrictOrderedRing F] in
theorem compression_from_pairs (D : Dataset n F) (α : Fin n → F) (st : StarSpec n F)
    (τ : Ori) (targetVal : F) (ps : List (KnotClass n F × F))
    (hst : st ∈ D.stars) (hbase : BaseFeasible D α) (hfst : ps.map Prod.fst = st.knots)
    (hpos : ∀ p ∈ ps, 0 < p.2) (horder : ps.Pairwise (fun p q => p.2 < q.2))
    (hret : ∀ p ∈ ps, KnotExternallyProtected D st p.1 → p.2 = α p.1.rep)
    (htargetPos : 0 < targetVal) (htargetKeep : ExternallyUsed D st st.target → targetVal = α st.target)
    (hrev : reversalAtMost τ (protectionCapacity D st-1)
      (differences targetVal (secantsFromPairs 0 0 ps))) :
    FocalCompression D st α (paperAssignPairs α st.target targetVal ps) τ := by
  let β := paperAssignPairs α st.target targetVal ps
  have hused := paperAssignPairs_eq_of_externallyUsed D α st targetVal ps hfst hret htargetKeep (hbase.2.1 st hst)
  refine ⟨paperAssignPairs_baseFeasible D α st targetVal ps hst hfst hpos horder hret
    htargetPos htargetKeep hbase,hused,?_,?_,?_,?_⟩
  · intro k hk hkp i hi
    have hm : k ∈ ps.map Prod.fst := hfst ▸ hk
    obtain ⟨p,hp,hpk⟩ := List.mem_map.mp hm
    have hip : i ∈ p.1.sources := hpk ▸ hi
    rw [paperAssignPairs_at_source α st.target targetVal ps (pairwise_sources_of_fst_eq st ps hfst) p hp i hip,
      hret p hp (hpk ▸ hkp)]
    exact (hbase.2.1 st hst p.1 (hpk ▸ hk) i hip).symm
  · intro u hu hne
    apply positiveSecants_congr_on_reps
    intro k hk
    exact hused k.rep ⟨u,hu,hne,Or.inr ⟨k,hk,k.rep_mem⟩⟩
  · exact paperAssignPairs_other_curvatureDiffs D α st targetVal ps hst hfst hret htargetKeep hbase
  · rw [paperAssignPairs_curvatureDiffs_eq α st targetVal ps hfst]
    exact hrev

/-- Arbitrary depth, arbitrary initial direction, and all protected tie buckets.
    The focal target is changed only when it has no outside role. -/
theorem arbitrary_depth_focal_compression (D : Dataset n F) (st : StarSpec n F)
    (α : Fin n → F) (τ : Ori) (L : Nat)
    (hst : st ∈ D.stars) (hbase : BaseFeasible D α)
    (hhigh : reversalAtMost τ L (curvatureDiffs α st)) :
    ∃ β : Fin n → F, FocalCompression D st α β τ := by
  classical
  cases hknots : st.knots with
  | nil =>
    refine ⟨α,⟨hbase,fun i hi => rfl,fun k hk hp i hi => rfl,
      fun u hu hn => rfl,fun u hu hn => rfl,?_⟩⟩
    have hc : curvatureDiffs α st = [] := by
      simp only [curvatureDiffs,positiveSecants,hknots,differences]
    rw [hc]
    exact ⟨[],List.Forall₂.nil,True.intro,by simp [switchCount]⟩
  | cons c cs =>
    have hth : (c::cs).Pairwise (fun a b : KnotClass n F => a.threshold < b.threshold) :=
      hknots ▸ st.threshold_strict
    have hgain : (c::cs).Pairwise (fun a b : KnotClass n F => α a.rep < α b.rep) := by
      simpa only [StrictGainOrder,hknots,List.pairwise_map] using hbase.2.2 st hst
    have hb : ∀ d ∈ c::cs, (0:F) < d.threshold := fun d hd => d.threshold_pos
    have hx : ∀ d ∈ c::cs, 0 < α d.rep := fun d hd => hbase.1 d.rep
    have hhead : compatibleEntry (α c.rep/c.threshold-α st.target) τ := by
      have hc : curvatureDiffs α st = (α c.rep/c.threshold-α st.target)::
          differences (α c.rep/c.threshold) (secantTail α c.threshold (α c.rep) cs) := by
        simp only [curvatureDiffs,positiveSecants,hknots,differences]
      rw [hc] at hhigh
      exact ((reversal_cons_tail_iff τ L _ _).mp hhigh).1
    by_cases htarget : ExternallyUsed D st st.target
    · let s₀ := α c.rep/c.threshold
      let tail := paperCompressSlopesAux D α st c.threshold (α c.rep) s₀ cs
      let slopes := s₀::tail.1
      let ps := integrateSlopePairs 0 0 (c::cs) slopes
      have hs₀ : 0 < s₀ := div_pos (hbase.1 c.rep) c.threshold_pos
      have hbt : ∀ d ∈ cs, c.threshold < d.threshold := (List.pairwise_cons.mp hth).1
      have hxt : ∀ d ∈ cs, α c.rep < α d.rep := (List.pairwise_cons.mp hgain).1
      have htl : tail.1.length = cs.length := paperCompressSlopesAux_length D α st _ _ _ cs
      have htp := paperCompressSlopesAux_positive D α st c.threshold (α c.rep) s₀ cs hs₀
        hbt hxt (List.pairwise_cons.mp hth).2 (List.pairwise_cons.mp hgain).2
      have hlen : slopes.length = (c::cs).length := by simp only [slopes,List.length_cons,htl]
      have hsp : ∀ s ∈ slopes, 0 < s := by
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact hs₀
        · exact htp.2 s hs
      have hfst : ps.map Prod.fst = st.knots := by
        rw [hknots]
        exact integrateSlopePairs_fst 0 0 (c::cs) slopes hlen
      have hsec : secantsFromPairs 0 0 ps = slopes :=
        secantsFromPairs_integrate 0 0 (c::cs) slopes hlen hb hth
      have hpairs := integrateSlopePairs_above_pairwise 0 0 (c::cs) slopes hlen hb hth hsp
      let tailPs := integrateSlopePairs c.threshold (α c.rep) cs tail.1
      have hps : ps = (c,α c.rep)::tailPs := by
        dsimp only [ps,slopes,tailPs,integrateSlopePairs]
        have he : (0:F)+s₀*(c.threshold-0) = α c.rep := by
          dsimp [s₀]
          field_simp [c.threshold_pos.ne']
          ring
        rw [he]
      have hretTail : ∀ p ∈ tailPs, KnotExternallyProtected D st p.1 → p.2 = α p.1.rep :=
        paperCompression_retains_protected D α st c.threshold (α c.rep) s₀ cs hbt hxt
          (List.pairwise_cons.mp hth).2 (List.pairwise_cons.mp hgain).2
      have hret : ∀ p ∈ ps, KnotExternallyProtected D st p.1 → p.2 = α p.1.rep := by
        intro p hp hprot
        rw [hps] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · rfl
        · exact hretTail p hp hprot
      have hpTail : protectedCountOn D st cs ≤ externallyProtectedCount D st := by
        unfold externallyProtectedCount protectedCountOn
        rw [hknots]
        simp only [List.filter_cons]
        split_ifs <;> simp
      have hcap : protectionCapacity D st-1 = externallyProtectedCount D st := by
        have ht : targetExternalBit D st = 1 := by simp [targetExternalBit,htarget]
        unfold protectionCapacity
        rw [ht]
        omega
      have hnz : (nonzeroSigns
          (differences s₀ tail.1)).length ≤ protectionCapacity D st-1 := by
        rw [hcap]
        exact (paperCompressSlopesAux_combinatorics D α st c.threshold (α c.rep) s₀ cs).2.1.trans hpTail
      have hrev : reversalAtMost τ (protectionCapacity D st-1)
          (differences (α st.target) (secantsFromPairs 0 0 ps)) := by
        rw [hsec]
        exact reversal_mono hnz (differences_reversal τ _ s₀ tail.1 hhead)
      exact ⟨paperAssignPairs α st.target (α st.target) ps,
        compression_from_pairs D α st τ (α st.target) ps hst hbase hfst hpairs.1 hpairs.2 hret
          (hbase.1 st.target) (fun _ => rfl) hrev⟩
    · let out := paperCompressSlopesAux D α st 0 0 (α st.target) (c::cs)
      let ps := integrateSlopePairs 0 0 (c::cs) out.1
      have hlen : out.1.length = (c::cs).length := paperCompressSlopesAux_length D α st _ _ _ _
      have hpos := paperCompressSlopesAux_positive D α st 0 0 (α st.target) (c::cs)
        (hbase.1 st.target) hb hx hth hgain
      have hfst : ps.map Prod.fst = st.knots := by
        rw [hknots]
        exact integrateSlopePairs_fst 0 0 (c::cs) out.1 hlen
      have hsec : secantsFromPairs 0 0 ps = out.1 :=
        secantsFromPairs_integrate 0 0 (c::cs) out.1 hlen hb hth
      have hpairs := integrateSlopePairs_above_pairwise 0 0 (c::cs) out.1 hlen hb hth hpos.2
      have hret : ∀ p ∈ ps, KnotExternallyProtected D st p.1 → p.2 = α p.1.rep :=
        paperCompression_retains_protected D α st 0 0 (α st.target) (c::cs) hb hx hth hgain
      have htargetKeep : ExternallyUsed D st st.target → out.2 = α st.target :=
        fun h => (htarget h).elim
      obtain ⟨rest,hshape⟩ := paperCompressSlopesAux_cons_shape D α st 0 0 (α st.target) c cs
      have hshape' : out.1 = out.2::rest := hshape
      have hcap : protectionCapacity D st-1 = externallyProtectedCount D st-1 := by
        simp [protectionCapacity,targetExternalBit,htarget]
      have hpFull : protectedCountOn D st (c::cs) = externallyProtectedCount D st := by
        rw [← hknots]
        rfl
      have hnz : (nonzeroSigns
          (differences out.2 rest)).length ≤ protectionCapacity D st-1 := by
        have h := (paperCompressSlopesAux_combinatorics D α st 0 0 (α st.target) (c::cs)).2.2
        change (nonzeroSigns (differences out.2 out.1)).length ≤
          protectedCountOn D st (c::cs)-1 at h
        rw [hpFull,hshape',nonzeroSigns_differences_same_cons] at h
        rwa [hcap]
      have hcomp : compatibleEntry (out.2-out.2) τ := by
        cases τ <;> simp [compatibleEntry]
      have hrev : reversalAtMost τ (protectionCapacity D st-1)
          (differences out.2 (secantsFromPairs 0 0 ps)) := by
        rw [hsec,hshape']
        exact reversal_mono hnz (differences_reversal τ _ _ rest hcomp)
      exact ⟨paperAssignPairs α st.target out.2 ps,
        compression_from_pairs D α st τ out.2 ps hst hbase hfst hpairs.1 hpairs.2 hret
          hpos.1 htargetKeep hrev⟩

end Kodd.OrderedReport
