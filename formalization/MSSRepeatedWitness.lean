import MSSRepeated
namespace MSS.Variation.Repeated
open PL
noncomputable section

theorem values_strict (A b y last : ℝ) (s : List GapWidth)
    (hA : 0 < A) (hl : 0 < last) (h : Positive s) :
    strictPoints b y (values A b y last s) := by
  induction s generalizing b y last with
  | nil => trivial
  | cons p s ih =>
    obtain ⟨g,d⟩ := p
    obtain ⟨hg,hd⟩ := h (g,d) (by simp)
    exact ⟨by linarith,by linarith [mul_pos hl hg],by linarith,by linarith,
      ih _ _ _ (div_pos hA hd) (fun p e => h p (by simp [e]))⟩

theorem aligned (A b y last : ℝ) (s : List GapWidth) :
    (values A b y last s).map Prod.fst = knots b s := by
  induction s generalizing b y last with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨g,d⟩ := p
    simp [values,knots,ih]

theorem matchesGain (L : ℝ → ℝ) (A b y last : ℝ) (s : List GapWidth)
    (h : PL.Fits L (values A b y last s)) : increments L A b s := by
  induction s generalizing b y last with
  | nil => trivial
  | cons p s ih =>
    obtain ⟨g,d⟩ := p
    refine ⟨?_,ih (b+g+d) (y+last*g+A) (A/d) (fun q e => h q (by simp [values,e]))⟩
    have a := h (b+g,y+last*g) (by simp [values])
    have b := h (b+g+d,y+last*g+A) (by simp [values])
    dsimp at a b
    linarith

theorem agreeSteps (L : ℝ → ℝ) (A b y last : ℝ) (s : List GapWidth) (h : Positive s)
    (p : L b = y) (fits : PL.Fits L (values A b y last s)) :
    steps last (slopes L b (knots b s)) = steps last (s.map (fun p => A/p.2)) := by
  induction s generalizing b y last with
  | nil => rfl
  | cons q s ih =>
    obtain ⟨g,d⟩ := q
    obtain ⟨hg,hd⟩ := h (g,d) (by simp)
    have a := fits (b+g,y+last*g) (by simp [values])
    have c := fits (b+g+d,y+last*g+A) (by simp [values])
    dsimp at a c
    have es : secant L b (b+g) = last := by
      rw [secant,a,p,show b+g-b = g by ring,show y+last*g-y = last*g by ring,
        mul_div_cancel_right₀ _ hg.ne']
    have et : secant L (b+g) (b+g+d) = A/d := by
      rw [secant,a,c,show b+g+d-(b+g) = d by ring,show y+last*g+A-(y+last*g) = A by ring]
    have r := ih (b+g+d) (y+last*g+A) (A/d) (fun p e => h p (by simp [e])) c
      (fun u v => fits u (by simp [values,v]))
    simp [knots,slopes,es,et,steps,edge,r]

theorem witness (b : ℝ) (hb : 0 < b) (s : List GapWidth) (h : Positive s) :
    ∃ L, Loss L ∧ L b = 1 ∧ increments L 1 b s ∧
      MaxTurns L (ν (1/b :: s.map (fun p => 1/p.2))) := by
  let ps := (b,(1:ℝ)) :: values 1 b 1 (1/b) s
  have ht : strictPoints 0 0 ps :=
    ⟨hb,zero_lt_one,values_strict _ _ _ _ s zero_lt_one (one_div_pos.mpr hb) h⟩
  let L := interpolate 0 0 1 ps
  obtain ⟨c,m,z,f⟩ := interpolate_spec _ _ _ _ zero_lt_one ht
  have fb : L b = 1 := f (b,1) (by simp [ps])
  have fv : PL.Fits L (values 1 b 1 (1/b) s) := fun p e => f p (List.mem_cons_of_mem _ e)
  have r := exactTurns 1 ps zero_lt_one ht
  have ev := agreeSteps L 1 b 1 (1/b) s h fb fv
  have p : ν (slopes L 0 (ps.map Prod.fst)) = ν (1/b :: s.map (fun p => 1/p.2)) := by
    change ν (slopes L 0 (b :: (values 1 b 1 (1/b) s).map Prod.fst)) = _
    rw [aligned,slopes,show secant L 0 b = 1/b by simp [secant,fb,show L 0 = 0 from z]]
    change count none (steps (1/b) (slopes L b (knots b s))) = count none (steps (1/b) (s.map (fun p => 1/p.2)))
    rw [ev]
  rw [p] at r
  exact ⟨L,⟨c.continuousOn,m.strictMonoOn _,z,unbounded _ _ _ _ zero_lt_one ht⟩,
    fb,matchesGain L _ _ _ _ s fv,r⟩
end
end MSS.Variation.Repeated
#check MSS.Variation.Repeated.witness
#print axioms MSS.Variation.Repeated.witness

