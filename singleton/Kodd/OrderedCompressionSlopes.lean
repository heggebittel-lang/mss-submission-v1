import Kodd.OrderedReport
import Kodd.SharpSigns
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace Kodd.OrderedReport

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-! The interpolation algorithm and its recursions are the ordered-field
    port of the supplied paper-compression proof in CurvatureMod.S02. -/

def StarUses {n : ℕ} (st : StarSpec n F) (i : Fin n) : Prop :=
  (i = st.target ∧ st.knots ≠ []) ∨ ∃ k ∈ st.knots, i ∈ k.sources

def ExternallyUsed {n : ℕ} (D : Dataset n F) (st : StarSpec n F) (i : Fin n) : Prop :=
  ∃ t ∈ D.stars, t ≠ st ∧ StarUses t i

def KnotExternallyProtected {n : ℕ} (D : Dataset n F) (st : StarSpec n F)
    (k : KnotClass n F) : Prop :=
  ∃ i ∈ k.sources, ExternallyUsed D st i

noncomputable def externallyProtectedBool {n : ℕ} (D : Dataset n F) (st : StarSpec n F)
    (k : KnotClass n F) : Bool := by
  classical
  exact decide (KnotExternallyProtected D st k)

noncomputable def targetExternalBit {n : ℕ} (D : Dataset n F) (st : StarSpec n F) : ℕ := by
  classical
  exact if ExternallyUsed D st st.target then 1 else 0

noncomputable def protectedCountOn
    {n : Nat}
    (D : Dataset n F)
    (st : StarSpec n F)
    (ks : List (KnotClass n F)) : Nat := by
  classical
  exact
    (ks.filter
      (fun c =>
        KnotExternallyProtected D st c)).length

/--
`paperCompressSlopesAux ... b₀ β₀ s₀ ks` returns `(ss, lead)`.

* `ss` has one secant slope for each knot in `ks`;
* `lead` is the common slope on the initial free block;
* if the list has no protected knot, `lead = s₀` and the whole tail is the
  linear extension with slope `s₀`;
* when the first protected knot is encountered, the chord slope from
  `(b₀,β₀)` to that anchor becomes `lead`.
-/
noncomputable def paperCompressSlopesAux
    {n : Nat}
    (D : Dataset n F)
    (α : Fin n → F)
    (st : StarSpec n F)
    (b₀ β₀ s₀ : F) :
    List (KnotClass n F) → List F × F
  | [] =>
      ([], s₀)
  | c :: cs =>
      if externallyProtectedBool D st c then
        let s :=
          (α c.rep - β₀) /
            (c.threshold - b₀)
        let tail :=
          paperCompressSlopesAux
            D α st
            c.threshold (α c.rep) s
            cs
        (s :: tail.1, s)
      else
        let tail :=
          paperCompressSlopesAux
            D α st b₀ β₀ s₀ cs
        (tail.2 :: tail.1, tail.2)

omit [IsStrictOrderedRing F] in
lemma paperCompressSlopesAux_length
    {n : Nat}
    (D : Dataset n F)
    (α : Fin n → F)
    (st : StarSpec n F)
    (b₀ β₀ s₀ : F)
    (ks : List (KnotClass n F)) :
    (paperCompressSlopesAux
      D α st b₀ β₀ s₀ ks).1.length =
      ks.length := by
  classical
  induction ks generalizing b₀ β₀ s₀ with
  | nil =>
      simp [paperCompressSlopesAux]
  | cons c cs ih =>
      by_cases hprot :
          KnotExternallyProtected D st c
      · simp [paperCompressSlopesAux, externallyProtectedBool, hprot, ih]
      · simp [paperCompressSlopesAux, externallyProtectedBool, hprot, ih]

omit [IsStrictOrderedRing F] in
lemma paperCompressSlopesAux_cons_shape
    {n : Nat}
    (D : Dataset n F)
    (α : Fin n → F)
    (st : StarSpec n F)
    (b₀ β₀ s₀ : F)
    (c : KnotClass n F)
    (cs : List (KnotClass n F)) :
    ∃ ss,
      (paperCompressSlopesAux
        D α st b₀ β₀ s₀ (c :: cs)).1
        =
      (paperCompressSlopesAux
        D α st b₀ β₀ s₀ (c :: cs)).2 :: ss := by
  classical
  by_cases hprot :
      KnotExternallyProtected D st c
  · simp [paperCompressSlopesAux, externallyProtectedBool, hprot]
  · simp [paperCompressSlopesAux, externallyProtectedBool, hprot]

omit [IsStrictOrderedRing F] in
private lemma nonzeroSigns_differences_cons_le_succ
    (prev s : F)
    (ss : List F) :
    (nonzeroSigns
      (differences prev (s :: ss))).length
      ≤
    (nonzeroSigns
      (differences s ss)).length + 1 := by
  simp only [differences]
  unfold nonzeroSigns
  simp only [List.filterMap_cons]
  cases h : forcedSign (s - prev) with
  | none =>
      simp
  | some η =>
      simp

omit [IsStrictOrderedRing F] in
lemma nonzeroSigns_differences_same_cons
    (s : F)
    (ss : List F) :
    (nonzeroSigns
      (differences s (s :: ss))).length
      =
    (nonzeroSigns
      (differences s ss)).length := by
  simp [differences, nonzeroSigns, forcedSign]

omit [IsStrictOrderedRing F] in
/-- Pure combinatorial half of the paper compression count. -/
lemma paperCompressSlopesAux_combinatorics
    {n : Nat}
    (D : Dataset n F)
    (α : Fin n → F)
    (st : StarSpec n F)
    (b₀ β₀ s₀ : F)
    (ks : List (KnotClass n F)) :
    let out :=
      paperCompressSlopesAux
        D α st b₀ β₀ s₀ ks
    let p := protectedCountOn D st ks
    (p = 0 → out.2 = s₀) ∧
    (nonzeroSigns
      (differences s₀ out.1)).length ≤ p ∧
    (nonzeroSigns
      (differences out.2 out.1)).length ≤ p - 1 := by
  classical
  induction ks generalizing b₀ β₀ s₀ with
  | nil =>
      simp [paperCompressSlopesAux, protectedCountOn,
        differences, nonzeroSigns]
  | cons c cs ih =>
      by_cases hprot :
          KnotExternallyProtected D st c
      · let s : F :=
          (α c.rep - β₀) /
            (c.threshold - b₀)
        let tail :=
          paperCompressSlopesAux
            D α st
            c.threshold (α c.rep) s
            cs
        have hih :=
          ih
            (b₀ := c.threshold)
            (β₀ := α c.rep)
            (s₀ := s)
        have hin :
            (nonzeroSigns
              (differences s tail.1)).length
              ≤
            protectedCountOn D st cs := by
          simpa [tail] using hih.2.1
        have hhead :
            (nonzeroSigns
              (differences s₀ (s :: tail.1))).length
              ≤
            (nonzeroSigns
              (differences s tail.1)).length + 1 :=
          nonzeroSigns_differences_cons_le_succ
            s₀ s tail.1
        have houtEq :
            paperCompressSlopesAux
                D α st b₀ β₀ s₀ (c :: cs)
              =
            (s :: tail.1, s) := by
          simp [paperCompressSlopesAux,
            externallyProtectedBool, hprot, s, tail]
        have hpEq :
            protectedCountOn D st (c :: cs) =
              protectedCountOn D st cs + 1 := by
          simp [protectedCountOn, hprot]
        dsimp only
        rw [houtEq, hpEq]
        simp only
        constructor
        · intro hzero
          omega
        · constructor
          · exact
              le_trans hhead
                (Nat.add_le_add_right hin 1)
          · rw [nonzeroSigns_differences_same_cons]
            simpa using hin

      · let tail :=
          paperCompressSlopesAux
            D α st b₀ β₀ s₀ cs
        have hih :=
          ih
            (b₀ := b₀)
            (β₀ := β₀)
            (s₀ := s₀)
        have hzero :
            protectedCountOn D st cs = 0 →
              tail.2 = s₀ := by
          simpa [tail] using hih.1
        have hin :
            (nonzeroSigns
              (differences s₀ tail.1)).length
              ≤
            protectedCountOn D st cs := by
          simpa [tail] using hih.2.1
        have hsharpTail :
            (nonzeroSigns
              (differences tail.2 tail.1)).length
              ≤
            protectedCountOn D st cs - 1 := by
          simpa [tail] using hih.2.2
        have hhead :
            (nonzeroSigns
              (differences s₀
                (tail.2 :: tail.1))).length
              ≤
            (nonzeroSigns
              (differences tail.2 tail.1)).length + 1 :=
          nonzeroSigns_differences_cons_le_succ
            s₀ tail.2 tail.1
        have houtEq :
            paperCompressSlopesAux
                D α st b₀ β₀ s₀ (c :: cs)
              =
            (tail.2 :: tail.1, tail.2) := by
          simp [paperCompressSlopesAux,
            externallyProtectedBool, hprot, tail]
        have hpEq :
            protectedCountOn D st (c :: cs) =
              protectedCountOn D st cs := by
          simp [protectedCountOn, hprot]
        dsimp only
        rw [houtEq, hpEq]
        simp only
        constructor
        · exact hzero
        · constructor
          · by_cases hpzero :
                protectedCountOn D st cs = 0
            · have hlead : tail.2 = s₀ :=
                hzero hpzero
              rw [hlead]
              rw [nonzeroSigns_differences_same_cons]
              simpa [hpzero] using hin
            · have hppos :
                  1 ≤ protectedCountOn D st cs := by
                omega
              have hstep :
                  (nonzeroSigns
                    (differences s₀
                      (tail.2 :: tail.1))).length
                    ≤
                  (protectedCountOn D st cs - 1) + 1 :=
                le_trans hhead
                  (Nat.add_le_add_right hsharpTail 1)
              omega
          · rw [nonzeroSigns_differences_same_cons]
            exact hsharpTail

/-- Integrate a list of positive interval slopes back to knot ordinates. -/
def integrateSlopePairs
    {n : Nat}
    (b₀ β₀ : F) :
    List (KnotClass n F) →
    List F →
    List (KnotClass n F × F)
  | c :: cs, s :: ss =>
      let v :=
        β₀ + s * (c.threshold - b₀)
      (c, v) ::
        integrateSlopePairs
          c.threshold v cs ss
  | _, _ =>
      []

omit [IsStrictOrderedRing F] in
lemma integrateSlopePairs_fst
    {n : Nat}
    (b₀ β₀ : F)
    (ks : List (KnotClass n F))
    (ss : List F)
    (hlen : ss.length = ks.length) :
    (integrateSlopePairs b₀ β₀ ks ss).map Prod.fst
      = ks := by
  induction ks generalizing b₀ β₀ ss with
  | nil =>
      have hnil : ss = [] := by
        simpa using hlen
      subst ss
      simp [integrateSlopePairs]
  | cons c cs ih =>
      cases ss with
      | nil =>
          simp at hlen
      | cons s ss =>
          simp only [List.length_cons] at hlen
          have htail : ss.length = cs.length := by
            omega
          simp [integrateSlopePairs, ih _ _ _ htail]

lemma integrateSlopePairs_above_pairwise
    {n : Nat}
    (b₀ β₀ : F)
    (ks : List (KnotClass n F))
    (ss : List F)
    (hlen : ss.length = ks.length)
    (hb : ∀ c ∈ ks, b₀ < c.threshold)
    (hth :
      List.Pairwise
        (fun a b : KnotClass n F =>
          a.threshold < b.threshold)
        ks)
    (hspos : ∀ s ∈ ss, 0 < s) :
    let ps := integrateSlopePairs b₀ β₀ ks ss
    (∀ p ∈ ps, β₀ < p.2) ∧
    List.Pairwise
      (fun p q : KnotClass n F × F =>
        p.2 < q.2)
      ps := by
  induction ks generalizing b₀ β₀ ss with
  | nil =>
      have hnil : ss = [] := by
        simpa using hlen
      subst ss
      simp [integrateSlopePairs]
  | cons c cs ih =>
      cases ss with
      | nil =>
          simp at hlen
      | cons s ss =>
          simp only [List.length_cons] at hlen
          have hs : 0 < s :=
            hspos s (by simp)
          have hbc : b₀ < c.threshold :=
            hb c (by simp)
          let v : F :=
            β₀ + s * (c.threshold - b₀)
          have hv : β₀ < v := by
            dsimp [v]
            have hΔ : 0 < c.threshold - b₀ := by
              linarith
            have hm : 0 < s * (c.threshold - b₀) :=
              mul_pos hs hΔ
            linarith
          rw [List.pairwise_cons] at hth
          have hbTail :
              ∀ d ∈ cs, c.threshold < d.threshold := by
            intro d hd
            exact hth.1 d hd
          have hsTail :
              ∀ q ∈ ss, 0 < q := by
            intro q hq
            exact hspos q (by simp [hq])
          have htailLen : ss.length = cs.length := by
            omega
          have htail :=
            ih
              (b₀ := c.threshold)
              (β₀ := v)
              (ss := ss)
              htailLen
              hbTail
              hth.2
              hsTail
          dsimp [integrateSlopePairs, v]
          constructor
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with hp | hp
            · subst p
              exact hv
            · exact lt_trans hv (htail.1 p hp)
          · rw [List.pairwise_cons]
            constructor
            · intro p hp
              exact htail.1 p hp
            · exact htail.2

def secantsFromPairs
    {n : Nat}
    (b₀ β₀ : F) :
    List (KnotClass n F × F) → List F
  | [] =>
      []
  | p :: ps =>
      ((p.2 - β₀) /
        (p.1.threshold - b₀)) ::
      secantsFromPairs
        p.1.threshold p.2 ps

lemma secantsFromPairs_integrate
    {n : Nat}
    (b₀ β₀ : F)
    (ks : List (KnotClass n F))
    (ss : List F)
    (hlen : ss.length = ks.length)
    (hb : ∀ c ∈ ks, b₀ < c.threshold)
    (hth :
      List.Pairwise
        (fun a b : KnotClass n F =>
          a.threshold < b.threshold)
        ks) :
    secantsFromPairs b₀ β₀
        (integrateSlopePairs b₀ β₀ ks ss)
      =
    ss := by
  induction ks generalizing b₀ β₀ ss with
  | nil =>
      have hnil : ss = [] := by
        simpa using hlen
      subst ss
      simp [integrateSlopePairs, secantsFromPairs]
  | cons c cs ih =>
      cases ss with
      | nil =>
          simp at hlen
      | cons s ss =>
          simp only [List.length_cons] at hlen
          have hbc : b₀ < c.threshold :=
            hb c (by simp)
          have hne : c.threshold - b₀ ≠ 0 := by
            linarith
          let v : F :=
            β₀ + s * (c.threshold - b₀)
          have hhead :
              (v - β₀) /
                  (c.threshold - b₀)
                = s := by
            dsimp [v]
            field_simp [hne]
            ring
          rw [List.pairwise_cons] at hth
          have hbTail :
              ∀ d ∈ cs, c.threshold < d.threshold := by
            intro d hd
            exact hth.1 d hd
          have htailLen : ss.length = cs.length := by
            omega
          simp only [integrateSlopePairs, secantsFromPairs]
          rw [hhead]
          exact congrArg (fun xs => s :: xs)
            (ih
              (b₀ := c.threshold)
              (β₀ := v)
              (ss := ss)
              htailLen hbTail hth.2)

lemma paperCompressSlopesAux_positive
    {n : Nat}
    (D : Dataset n F)
    (α : Fin n → F)
    (st : StarSpec n F)
    (b₀ β₀ s₀ : F)
    (ks : List (KnotClass n F))
    (hs₀ : 0 < s₀)
    (hb : ∀ c ∈ ks, b₀ < c.threshold)
    (hβ : ∀ c ∈ ks, β₀ < α c.rep)
    (hth :
      List.Pairwise
        (fun a b : KnotClass n F =>
          a.threshold < b.threshold)
        ks)
    (hgain :
      List.Pairwise
        (fun a b : KnotClass n F =>
          α a.rep < α b.rep)
        ks) :
    let out :=
      paperCompressSlopesAux
        D α st b₀ β₀ s₀ ks
    0 < out.2 ∧
      (∀ s ∈ out.1, 0 < s) := by
  classical
  induction ks generalizing b₀ β₀ s₀ with
  | nil =>
      simp [paperCompressSlopesAux, hs₀]
  | cons c cs ih =>
      rw [List.pairwise_cons] at hth hgain
      by_cases hprot :
          KnotExternallyProtected D st c
      · let s : F :=
          (α c.rep - β₀) /
            (c.threshold - b₀)
        let tail :=
          paperCompressSlopesAux
            D α st c.threshold (α c.rep) s cs
        have hnum : 0 < α c.rep - β₀ := by
          have := hβ c (by simp)
          linarith
        have hden : 0 < c.threshold - b₀ := by
          have := hb c (by simp)
          linarith
        have hs : 0 < s := by
          dsimp [s]
          exact div_pos hnum hden
        have hbTail :
            ∀ d ∈ cs, c.threshold < d.threshold := by
          intro d hd
          exact hth.1 d hd
        have hβTail :
            ∀ d ∈ cs, α c.rep < α d.rep := by
          intro d hd
          exact hgain.1 d hd
        have htail0 :=
          ih
            (b₀ := c.threshold)
            (β₀ := α c.rep)
            (s₀ := s)
            hs hbTail hβTail
            hth.2 hgain.2
        have htail :
            0 < tail.2 ∧
              (∀ q ∈ tail.1, 0 < q) := by
          simpa [tail] using htail0
        have houtEq :
            paperCompressSlopesAux
                D α st b₀ β₀ s₀ (c :: cs)
              =
            (s :: tail.1, s) := by
          simp [paperCompressSlopesAux,
            externallyProtectedBool, hprot, s, tail]
        dsimp only
        rw [houtEq]
        simp only
        constructor
        · exact hs
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with hq | hq
          · subst q
            exact hs
          · exact htail.2 q hq

      · let tail :=
          paperCompressSlopesAux
            D α st b₀ β₀ s₀ cs
        have hbTail :
            ∀ d ∈ cs, b₀ < d.threshold := by
          intro d hd
          exact hb d (by simp [hd])
        have hβTail :
            ∀ d ∈ cs, β₀ < α d.rep := by
          intro d hd
          exact hβ d (by simp [hd])
        have htail0 :=
          ih
            (b₀ := b₀)
            (β₀ := β₀)
            (s₀ := s₀)
            hs₀ hbTail hβTail
            hth.2 hgain.2
        have htail :
            0 < tail.2 ∧
              (∀ q ∈ tail.1, 0 < q) := by
          simpa [tail] using htail0
        have houtEq :
            paperCompressSlopesAux
                D α st b₀ β₀ s₀ (c :: cs)
              =
            (tail.2 :: tail.1, tail.2) := by
          simp [paperCompressSlopesAux,
            externallyProtectedBool, hprot, tail]
        dsimp only
        rw [houtEq]
        simp only
        constructor
        · exact htail.1
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with hq | hq
          · subst q
            exact htail.1
          · exact htail.2 q hq

omit [IsStrictOrderedRing F] in
/-- Prepending one free knot on the current lead line does not change any
later integrated ordinate. -/
lemma integrateSlopePairs_prepend_lead
    {n : Nat}
    (D : Dataset n F)
    (α : Fin n → F)
    (st : StarSpec n F)
    (b₀ β₀ s₀ : F)
    (c : KnotClass n F)
    (cs : List (KnotClass n F)) :
    let tail :=
      paperCompressSlopesAux
        D α st b₀ β₀ s₀ cs
    let v :=
      β₀ + tail.2 * (c.threshold - b₀)
    integrateSlopePairs
        b₀ β₀
        (c :: cs)
        (tail.2 :: tail.1)
      =
    (c, v) ::
      integrateSlopePairs
        b₀ β₀ cs tail.1 := by
  classical
  dsimp
  cases cs with
  | nil =>
      simp [paperCompressSlopesAux, integrateSlopePairs]
  | cons d ds =>
      let tail :=
        paperCompressSlopesAux
          D α st b₀ β₀ s₀ (d :: ds)
      rcases
        paperCompressSlopesAux_cons_shape
          D α st b₀ β₀ s₀ d ds
        with ⟨rest, hshape⟩
      have hshape' : tail.1 = tail.2 :: rest := by
        simpa [tail] using hshape
      let v : F :=
        β₀ + tail.2 * (c.threshold - b₀)
      let w : F :=
        β₀ + tail.2 * (d.threshold - b₀)
      have hw :
          v + tail.2 * (d.threshold - c.threshold) = w := by
        dsimp [v, w]
        ring
      rw [hshape']
      simp only [integrateSlopePairs]
      change
        (c, v) ::
            (d,
              v + tail.2 *
                (d.threshold - c.threshold)) ::
            integrateSlopePairs
              d.threshold
              (v + tail.2 *
                (d.threshold - c.threshold))
              ds rest
          =
        (c, v) ::
            (d, w) ::
            integrateSlopePairs
              d.threshold w ds rest
      rw [hw]

/-- Protected anchors keep their original pooled gain after integration. -/
lemma paperCompression_retains_protected
    {n : Nat}
    (D : Dataset n F)
    (α : Fin n → F)
    (st : StarSpec n F)
    (b₀ β₀ s₀ : F)
    (ks : List (KnotClass n F))
    (hb : ∀ c ∈ ks, b₀ < c.threshold)
    (hβ : ∀ c ∈ ks, β₀ < α c.rep)
    (hth :
      List.Pairwise
        (fun a b : KnotClass n F =>
          a.threshold < b.threshold)
        ks)
    (hgain :
      List.Pairwise
        (fun a b : KnotClass n F =>
          α a.rep < α b.rep)
        ks) :
    let out :=
      paperCompressSlopesAux
        D α st b₀ β₀ s₀ ks
    let ps :=
      integrateSlopePairs b₀ β₀ ks out.1
    ∀ p ∈ ps,
      KnotExternallyProtected D st p.1 →
        p.2 = α p.1.rep := by
  classical
  induction ks generalizing b₀ β₀ s₀ with
  | nil =>
      simp [integrateSlopePairs]
  | cons c cs ih =>
      rw [List.pairwise_cons] at hth hgain
      by_cases hprot :
          KnotExternallyProtected D st c
      · let s : F :=
          (α c.rep - β₀) /
            (c.threshold - b₀)
        let tail :=
          paperCompressSlopesAux
            D α st c.threshold (α c.rep) s cs
        have hden : c.threshold - b₀ ≠ 0 := by
          have := hb c (by simp)
          linarith
        have hv :
            β₀ + s * (c.threshold - b₀)
              = α c.rep := by
          dsimp [s]
          field_simp [hden]
          ring
        have hbTail :
            ∀ d ∈ cs, c.threshold < d.threshold := by
          intro d hd
          exact hth.1 d hd
        have hβTail :
            ∀ d ∈ cs, α c.rep < α d.rep := by
          intro d hd
          exact hgain.1 d hd
        have htail0 :=
          ih
            (b₀ := c.threshold)
            (β₀ := α c.rep)
            (s₀ := s)
            hbTail hβTail hth.2 hgain.2
        have htail :
            ∀ p ∈
                integrateSlopePairs
                  c.threshold (α c.rep) cs tail.1,
              KnotExternallyProtected D st p.1 →
                p.2 = α p.1.rep := by
          simpa [tail] using htail0
        have houtEq :
            paperCompressSlopesAux
                D α st b₀ β₀ s₀ (c :: cs)
              =
            (s :: tail.1, s) := by
          simp [paperCompressSlopesAux,
            externallyProtectedBool, hprot, s, tail]
        dsimp only
        rw [houtEq]
        simp only [integrateSlopePairs]
        rw [hv]
        intro p hp hpProt
        simp only [List.mem_cons] at hp
        rcases hp with hp | hp
        · subst p
          rfl
        · exact htail p hp hpProt

      · let tail :=
          paperCompressSlopesAux
            D α st b₀ β₀ s₀ cs
        have hbTail :
            ∀ d ∈ cs, b₀ < d.threshold := by
          intro d hd
          exact hb d (by simp [hd])
        have hβTail :
            ∀ d ∈ cs, β₀ < α d.rep := by
          intro d hd
          exact hβ d (by simp [hd])
        have htail0 :=
          ih
            (b₀ := b₀)
            (β₀ := β₀)
            (s₀ := s₀)
            hbTail hβTail hth.2 hgain.2
        have htail :
            ∀ p ∈
                integrateSlopePairs
                  b₀ β₀ cs tail.1,
              KnotExternallyProtected D st p.1 →
                p.2 = α p.1.rep := by
          simpa [tail] using htail0
        have houtEq :
            paperCompressSlopesAux
                D α st b₀ β₀ s₀ (c :: cs)
              =
            (tail.2 :: tail.1, tail.2) := by
          simp [paperCompressSlopesAux,
            externallyProtectedBool, hprot, tail]
        have hpre :
            integrateSlopePairs
                b₀ β₀
                (c :: cs)
                (tail.2 :: tail.1)
              =
            (c,
              β₀ + tail.2 *
                (c.threshold - b₀)) ::
              integrateSlopePairs
                b₀ β₀ cs tail.1 := by
          simpa [tail] using
            integrateSlopePairs_prepend_lead
              D α st b₀ β₀ s₀ c cs
        dsimp only
        rw [houtEq]
        simp only
        rw [hpre]
        intro p hp hpProt
        simp only [List.mem_cons] at hp
        rcases hp with hp | hp
        · subst p
          exact (hprot hpProt).elim
        · exact htail p hp hpProt

def paperAssignPairs
    {n : Nat}
    (α : Fin n → F)
    (target : Fin n)
    (targetVal : F) :
    List (KnotClass n F × F) →
    Fin n → F
  | [], j =>
      if j = target then targetVal else α j
  | p :: ps, j =>
      if j ∈ p.1.sources then
        p.2
      else
        paperAssignPairs α target targetVal ps j


noncomputable def externallyProtectedCount {n : ℕ} (D : Dataset n F) (st : StarSpec n F) : ℕ :=
  protectedCountOn D st st.knots

end Kodd.OrderedReport