import Kodd.Utility
import Kodd.OrderedGains

set_option autoImplicit false

namespace Kodd

noncomputable def sampleSlopes (L : ℝ → ℝ) (b : ℝ) : List ℝ → List ℝ
  | [] => []
  | t::ts => ((L t-L b)/(t-b)) :: sampleSlopes L t ts

noncomputable def pointSlopes (b v : ℝ) : List (ℝ × ℝ) → List ℝ
  | [] => []
  | (t,w)::ps => ((w-v)/(t-b)) :: pointSlopes t w ps

private theorem sampleSlopes_cut (L : ℝ → ℝ) (b c : ℝ) (xs ys : List ℝ) :
    sampleSlopes L b (xs++c::ys) = sampleSlopes L b (xs++[c]) ++ sampleSlopes L c ys := by
  induction xs generalizing b with
  | nil => rfl
  | cons t xs ih => simp [sampleSlopes,ih]

theorem sampleSlopes_congr {L M : ℝ → ℝ} (b : ℝ) (xs : List ℝ)
    (h : ∀ t ∈ b::xs, L t = M t) : sampleSlopes L b xs = sampleSlopes M b xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons t xs ih =>
    rw [sampleSlopes,sampleSlopes,h b List.mem_cons_self,
      h t (List.mem_cons_of_mem _ List.mem_cons_self)]
    exact congrArg _ (ih t (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem affine_sample (L : ℝ → ℝ) (b c v s : ℝ) (xs : List ℝ)
    (ho : increasingFrom b xs)
    (h : ∀ t ∈ b::xs, L t = affinePiece c v s t) :
    sampleSlopes L b xs = List.replicate xs.length s := by
  induction xs generalizing b with
  | nil => rfl
  | cons t xs ih =>
    have hb : b < t := ho.1
    have hs : (L t-L b)/(t-b) = s := by
      rw [h t (List.mem_cons_of_mem _ List.mem_cons_self),h b List.mem_cons_self]
      apply (div_eq_iff (sub_pos.mpr hb).ne').mpr
      unfold affinePiece
      ring
    rw [sampleSlopes,hs,List.length_cons,List.replicate_succ]
    exact congrArg _ (ih t ho.2 (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- The added sampling knots repeat a neighboring secant. Knots after the
    last recorded threshold repeat the terminal continuation slope. -/
inductive SlopeRefines : ℝ → List ℝ → List ℝ → Prop
  | last (s : ℝ) (k : ℕ) : SlopeRefines s [] (List.replicate k s)
  | next (s m : ℝ) (k : ℕ) {xs ys : List ℝ} :
      SlopeRefines m xs ys → SlopeRefines s (m::xs) (List.replicate (k+1) m ++ ys)

private theorem differences_repeat (s : ℝ) (n : ℕ) (xs : List ℝ) :
    differences s (List.replicate n s ++ xs) =
      List.replicate n 0 ++ differences s xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,differences,ih]

private theorem nonzeroSigns_zero_prefix (k : ℕ) (xs : List ℝ) :
    nonzeroSigns (List.replicate k 0 ++ xs) = nonzeroSigns xs := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ,nonzeroSigns,forcedSign] using ih

private theorem SlopeRefines.nonzero_eq {s : ℝ} {xs ys : List ℝ} (h : SlopeRefines s xs ys) :
    nonzeroSigns (differences s ys) = nonzeroSigns (differences s xs) := by
  induction h with
  | last s k =>
    have h := differences_repeat s k []
    simp only [List.append_nil,differences] at h
    rw [h]
    simpa only [List.append_nil,differences] using nonzeroSigns_zero_prefix k []
  | @next s m k xs ys _ ih =>
    simp only [List.replicate_succ,List.cons_append,differences,differences_repeat]
    simp only [nonzeroSigns,List.filterMap_cons] at ih ⊢
    rw [← nonzeroSigns,nonzeroSigns_zero_prefix,nonzeroSigns,ih]

theorem SlopeRefines.reversal_iff {s : ℝ} {xs ys : List ℝ} (h : SlopeRefines s xs ys)
    (τ : Ori) (K : ℕ) :
    reversalAtMost τ K (differences s ys) ↔ reversalAtMost τ K (differences s xs) := by
  have hz := h.nonzero_eq
  simp only [P1_sign_completion]
  cases h with
  | last s k =>
    have h := differences_repeat s k []
    simp only [List.append_nil,differences] at h
    change nonzeroSigns (differences s (List.replicate k s)) = nonzeroSigns [] at hz
    rw [h] at hz ⊢
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.replicate_succ] at hz ⊢
      simp [closedReversalAtMost,forcedSign,hz,differences,nonzeroSigns]
  | @next s m k xs ys _ =>
    simp only [List.replicate_succ,List.cons_append,differences] at hz ⊢
    simp only [closedReversalAtMost,hz]

private theorem split_increasing {b c : ℝ} {pre post : List ℝ}
    (h : increasingFrom b (pre++c::post)) :
    increasingFrom b (pre++[c]) ∧ increasingFrom c post ∧ ∀ t ∈ pre, t < c := by
  obtain ⟨hgt,hpair⟩ := (increasingFrom_iff b _).mp h
  obtain ⟨hpre,hpost,hcross⟩ := List.pairwise_append.mp hpair
  have hlast (t : ℝ) (ht : t ∈ pre) := hcross t ht c List.mem_cons_self
  refine ⟨(increasingFrom_iff b _).mpr ⟨fun t ht => hgt t ?_,?_⟩,
    (increasingFrom_iff c _).mpr (List.pairwise_cons.mp hpost),hlast⟩
  · rw [List.mem_append] at ht ⊢
    refine ht.imp id ?_
    intro ht
    rw [List.mem_singleton.mp ht]
    exact List.mem_cons_self
  · refine List.pairwise_append.mpr ⟨hpre,List.Pairwise.cons (by simp) List.Pairwise.nil,?_⟩
    intro t ht u hu
    rw [List.mem_singleton.mp hu]
    exact hlast t ht

/-- The full observed grid can be refined without spending another switch.
    This statement uses the slopes sampled from the actual interpolant. -/
theorem interpolate_subdivision (b v s : ℝ) (ps : List (ℝ × ℝ)) (hs : 0 < s)
    (hp : strictPoints b v ps) (xs : List ℝ) (ho : increasingFrom b xs)
    (hm : ∀ p ∈ ps, p.1 ∈ xs) :
    SlopeRefines s (pointSlopes b v ps) (sampleSlopes (interpolate b v s ps) b xs) := by
  induction ps generalizing b v s xs with
  | nil =>
    have he := affine_sample (interpolate b v s []) b b v s xs ho (fun _ _ => rfl)
    rw [he]
    exact .last s xs.length
  | cons p ps ih =>
    obtain ⟨c,w⟩ := p
    obtain ⟨hbc,hvw,hps⟩ := hp
    let t := (w-v)/(c-b)
    have ht : 0 < t := div_pos (sub_pos.mpr hvw) (sub_pos.mpr hbc)
    have hmem : c ∈ xs := hm (c,w) List.mem_cons_self
    obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp hmem
    obtain ⟨hpre,hpost,hlast⟩ := split_increasing (by exact ho)
    let L := interpolate b v s ((c,w)::ps)
    let R := interpolate c w t ps
    have hleft (z : ℝ) (hz : z ≤ c) : L z = affinePiece b v t z := by
      simp [L,interpolate,spliceAt,hz,t]
    have hright (z : ℝ) (hz : c < z) : L z = R z := by
      simp [L,R,interpolate,spliceAt,not_le_of_gt hz,t]
    have hec : L c = R c := by
      rw [hleft c le_rfl,affinePiece_right b v c w hbc]
      exact (interpolate_spec c w t ps ht hps).2.2.1.symm
    have hl : sampleSlopes L b (pre++[c]) = List.replicate (pre.length+1) t := by
      simpa only [List.length_append,List.length_singleton] using
        affine_sample L b b v t (pre++[c]) hpre (by
          intro z hz
          apply hleft
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hbc.le
          · rcases List.mem_append.mp hz with hz | hz
            · exact (hlast z hz).le
            · exact (List.mem_singleton.mp hz).le)
    have hr : sampleSlopes L c post = sampleSlopes R c post := by
      apply sampleSlopes_congr
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hec
      · exact hright _ (increasingFrom_all_lt c _ hpost z hz)
    have hm' (p : ℝ × ℝ) (hp : p ∈ ps) : p.1 ∈ post := by
      have hgt := (strictPoints_all_gt c w ps hps p hp).1
      rcases List.mem_append.mp (hm p (List.mem_cons_of_mem _ hp)) with h | h
      · exact (not_lt_of_ge hgt.le (hlast _ h)).elim
      · exact (List.mem_cons.mp h).resolve_left hgt.ne'
    change SlopeRefines s (t::pointSlopes c w ps) (sampleSlopes L b (pre++c::post))
    rw [sampleSlopes_cut,hl,hr]
    exact .next s t pre.length (ih c w t ht hps post hpost hm')

theorem interpolate_reaches (b v s : ℝ) (ps : List (ℝ × ℝ)) (hs : 0 < s)
    (hp : strictPoints b v ps) (w : ℝ) (hw : v ≤ w) :
    ∃ t ≥ b, interpolate b v s ps t = w := by
  induction ps generalizing b v s with
  | nil =>
    have hq : 0 ≤ (w-v)/s := div_nonneg (sub_nonneg.mpr hw) hs.le
    refine ⟨b+(w-v)/s,by linarith,?_⟩
    change v+s*(b+(w-v)/s-b) = w
    field_simp [hs.ne'] <;> ring
  | cons p ps ih =>
    obtain ⟨c,u⟩ := p
    obtain ⟨hbc,hvu,hps⟩ := hp
    let d := (u-v)/(c-b)
    have hd : 0 < d := div_pos (sub_pos.mpr hvu) (sub_pos.mpr hbc)
    by_cases hu : w ≤ u
    · let t := b+(w-v)/d
      have ht₁ : b ≤ t := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hw) hd.le)
      have hq : (w-v)/d ≤ c-b := by
        apply (div_le_iff₀ hd).mpr
        rw [mul_comm,div_mul_cancel₀ _ (sub_pos.mpr hbc).ne']
        exact sub_le_sub_right hu _
      have ht₂ : t ≤ c := by dsimp [t]; linarith
      refine ⟨t,ht₁,?_⟩
      rw [interpolate,spliceAt,if_pos ht₂]
      change v+d*(b+(w-v)/d-b) = w
      field_simp [hd.ne'] <;> ring
    · obtain ⟨t,ht,he⟩ := ih c u d hd hps (le_of_not_ge hu)
      have hct : c < t := by
        refine lt_of_le_of_ne ht ?_
        intro ht'
        subst t
        rw [(interpolate_spec c u d ps hd hps).2.2.1] at he
        exact hu he.ge
      refine ⟨t,hbc.le.trans ht,?_⟩
      simpa [interpolate,spliceAt,not_le_of_gt hct,d] using he

end Kodd
