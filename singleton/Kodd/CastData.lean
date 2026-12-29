import Kodd.Rationality

set_option autoImplicit false

namespace Kodd

variable {n : Nat}

def Knot.castReal (k : Knot n ℚ) : Knot n ℝ :=
  ⟨(k.threshold : ℝ), castVec k.rep, k.sources.map castVec⟩

def Star.castReal (st : Star n ℚ) : Star n ℝ :=
  ⟨st.target, st.knots.map Knot.castReal⟩

def Data.castReal (D : Data n ℚ) : Data n ℝ := ⟨D.stars.map Star.castReal⟩

@[simp] theorem castVec_scaleRow (t : ℚ) (r : Row n ℚ) :
    castVec (scaleRow t r) = scaleRow (t : ℝ) (castVec r) := by
  ext i
  simp [castVec, scaleRow]

@[simp] theorem castVec_basisRow (i : Fin n) :
    castVec (basisRow i : Row n ℚ) = basisRow i := by
  ext j
  by_cases h : j = i <;> simp [castVec, basisRow, h]

theorem H_castReal (D : Data n ℚ) : H D.castReal = (H D).map castVec := by
  simp [H, Data.castReal, Star.castReal, Knot.castReal, List.map_flatMap,
    List.flatMap_map, List.map_map, Function.comp_def]

theorem incrementRows_castReal (ks : List (Knot n ℚ)) (c : Row n ℚ) :
    incrementRowsFrom (castVec c) (ks.map Knot.castReal) =
      (incrementRowsFrom c ks).map castVec := by
  induction ks generalizing c with
  | nil => rfl
  | cons k ks ih => simp [incrementRowsFrom, Knot.castReal, ih]

theorem M_castReal (D : Data n ℚ) : M D.castReal = (M D).map castVec := by
  simp only [M, Data.castReal, Star.castReal, List.flatMap_map, Function.comp_def,
    ← castVec_zero, incrementRows_castReal, List.map_flatMap]

theorem secantRows_castReal (ks : List (Knot n ℚ)) (b : ℚ) (c : Row n ℚ) :
    secantRowsFrom (b : ℝ) (castVec c) (ks.map Knot.castReal) =
      (secantRowsFrom b c ks).map castVec := by
  induction ks generalizing b c with
  | nil => rfl
  | cons k ks ih =>
    simp [secantRowsFrom, Knot.castReal, ih]

theorem differenceRows_castReal (rs : List (Row n ℚ)) (c : Row n ℚ) :
    differenceRows (castVec c) (rs.map castVec) = (differenceRows c rs).map castVec := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih => simp [differenceRows, ih]

theorem curvatureRows_castReal (st : Star n ℚ) :
    curvatureRows st.castReal = (curvatureRows st).map castVec := by
  unfold curvatureRows
  rw [Star.castReal, ← castVec_basisRow, ← castVec_zero, ← Rat.cast_zero,
    secantRows_castReal, differenceRows_castReal]

theorem signedRows_castReal (rs : List (Row n ℚ)) (σ : List Ori) :
    signedRows (rs.map castVec) σ = (signedRows rs σ).map castVec := by
  induction rs generalizing σ with
  | nil => cases σ <;> rfl
  | cons r rs ih =>
    cases σ with
    | nil => rfl
    | cons τ σ => cases τ <;> simp [signedRows, signedRow, ih]

theorem G_castReal (stars : List (Star n ℚ)) (patterns : List (List Ori)) :
    G (stars.map Star.castReal) patterns = (G stars patterns).map castVec := by
  induction stars generalizing patterns with
  | nil => cases patterns <;> rfl
  | cons st sts ih =>
    cases patterns with
    | nil => rfl
    | cons σ σs => simp [G, curvatureRows_castReal, signedRows_castReal, ih]

theorem admissible_castReal (stars : List (Star n ℚ)) (patterns : List (List Ori))
    (τ : Ori) (K : Nat) :
    admissible τ K (stars.map Star.castReal) patterns ↔ admissible τ K stars patterns := by
  simp [admissible, Star.castReal]

theorem matrixCell_real_nonempty_iff_rat (D : Data n ℚ) (patterns : List (List Ori)) :
    (∃ x : Row n ℝ, matrixCell D.castReal patterns x) ↔
      ∃ q : Row n ℚ, matrixCell D patterns q := by
  simp_rw [matrixCell_iff_strictCone]
  rw [H_castReal, M_castReal]
  simp only [Data.castReal, G_castReal, List.length_map, exists_and_left]
  exact and_congr_right (fun _ => strictCone_real_nonempty_iff_rat _ _ _)

/-- Equality is at the level of NONEMPTINESS. Real gain vectors are not
    identified with rational gain vectors. The theorem applies to arbitrary
    rational coefficient rows, hence also to known overlapping gain bundles. -/
theorem fixed_real_nonempty_iff_rat (D : Data n ℚ) (τ : Ori) (K : Nat) :
    (∃ x : Row n ℝ, fixedAt D.castReal τ K x) ↔
      ∃ q : Row n ℚ, fixedAt D τ K q := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨patterns, ha, hc⟩ := (fixed_matrix_representation D.castReal τ K x).mp hx
    obtain ⟨q, hq⟩ := (matrixCell_real_nonempty_iff_rat D patterns).mp ⟨x, hc⟩
    exact ⟨q, (fixed_matrix_representation D τ K q).mpr
      ⟨patterns, (admissible_castReal D.stars patterns τ K).mp ha, hq⟩⟩
  · rintro ⟨q, hq⟩
    obtain ⟨patterns, ha, hc⟩ := (fixed_matrix_representation D τ K q).mp hq
    obtain ⟨x, hx⟩ := (matrixCell_real_nonempty_iff_rat D patterns).mpr ⟨q, hc⟩
    exact ⟨x, (fixed_matrix_representation D.castReal τ K x).mpr
      ⟨patterns, (admissible_castReal D.stars patterns τ K).mpr ha, hx⟩⟩

end Kodd
