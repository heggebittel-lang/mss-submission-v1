import MSSAnswerLink

/-! A common valuation at every trade. The local cap uses the observed
grid only. Extension to all grids is a separate condition. -/
namespace MSS.Link
open Kodd PL
noncomputable section
variable {n : ℕ} {D : Report (Fin n)} {B : List (BundleQuery n)}
variable {α : Row n ℝ} {Y : Fin n → ℝ → ℝ}

def recorded (D : Report (Fin n)) (Y : Fin n → ℝ → ℝ) (j : Fin n) :=
  Variation.differences 0 0 (points D Y j)

def Pinned (D : Report (Fin n)) (b : Bool) (k : ℕ) (α : Row n ℝ) :=
  ∃ Y, Chart D α Y ∧ ∀ j, Variation.FixedSigns b (α j) k (recorded D Y j)

def Independent (D : Report (Fin n)) (k : ℕ) (α : Row n ℝ) :=
  ∃ Y, Chart D α Y ∧ ∀ j, Variation.FreeSigns (α j) k (recorded D Y j)

theorem Tracks.perRow (h : Tracks D B) (o : Exact D α Y) (j : Fin n) (τ : Ori) (k : ℕ) :
    reversalAtMost τ k (curvature (groupStar B j) α) ↔
      Variation.FixedSigns (sign τ) (α j) k (recorded D Y j) := by
  rw [(star_grid_base_and_curvature _ α (h.points_eq o j)).2,lists,assignments]
  rfl

theorem Tracks.fixed (h : Tracks D B) (τ : Ori) (k : ℕ) (α : Row n ℝ) :
    fixedAt (normalizedBundleData B) τ k α ↔ Pinned D (sign τ) k α := by
  constructor
  · rintro ⟨v,r⟩
    obtain ⟨Y,t⟩ := h.toChart v
    exact ⟨Y,t,fun j => (h.perRow t.2.1 j τ k).mp (r _ (groupStar_mem B j))⟩
  rintro ⟨Y,t,u⟩
  refine ⟨h.toBase t,?_⟩
  intro st hs
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
  exact (h.perRow t.2.1 j τ k).mpr (u j)

theorem Tracks.common (h : Tracks D B) (k : ℕ) (α : Row n ℝ) :
    commonAt (normalizedBundleData B) k α ↔ ∃ b, Pinned D b k α := by
  rw [commonAt,h.fixed,h.fixed]
  simp only [sign,Bool.exists_bool]
  tauto

theorem Tracks.free (h : Tracks D B) (k : ℕ) (α : Row n ℝ) :
    freeAt (normalizedBundleData B) k α ↔ Independent D k α := by
  constructor
  · rintro ⟨v,r⟩
    obtain ⟨Y,t⟩ := h.toChart v
    refine ⟨Y,t,fun j => ?_⟩
    obtain ⟨τ,s⟩ := r _ (groupStar_mem B j)
    obtain ⟨l,a,_,b⟩ := (h.perRow t.2.1 j τ k).mp s
    exact ⟨l,a,b⟩
  rintro ⟨Y,t,u⟩
  refine ⟨h.toBase t,?_⟩
  intro st hs
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
  obtain ⟨l,a,b⟩ := u j
  cases l with
  | nil => exact ⟨.plus,(h.perRow t.2.1 j .plus k).mpr ⟨[],a,trivial,b⟩⟩
  | cons s l =>
    exact ⟨dir s,(h.perRow t.2.1 j (dir s) k).mpr ⟨s::l,a,sign_dir s,b⟩⟩

def sumGifts (α : Row n ℝ) (S : Finset (Fin n)) := ∑ i ∈ S, α i

theorem Tracks.valuation (h : Tracks D B) (α : Row n ℝ) :
    base (normalizedBundleData B) α ↔ (∀ i, 0 < α i) ∧
      Realized D (sumGifts α) (fun _ => 0) := by
  rw [h.base_iff]
  have all (x y z : ℝ) (ps : List (ℝ × ℝ)) : Run 0 x y z ps := by
    induction ps generalizing x y z with
    | nil => trivial
    | cons a ps ih => exact ⟨by simp,ih _ _ _⟩
  have test (p : ∀ i, 0 < α i) := (additive_iff (sumGifts α)).mpr ⟨α,p,fun _ => rfl⟩
  have rep (p : ∀ i, 0 < α i) := full D (fun _ => 0)
    (W := sumGifts α) (fun i S n => sub_pos.mp ((test p).pos i S n)) (test p).zero
  constructor
  · rintro ⟨Y,p,o,m⟩
    exact ⟨p,(rep p).mp ⟨Y,o,fun j => ⟨m j,all _ _ _ _⟩⟩⟩
  rintro ⟨p,e⟩
  obtain ⟨Y,o,m⟩ := (rep p).mpr e
  exact ⟨Y,p,o,fun j => (m j).1⟩

theorem Tracks.utility (h : Tracks D B) (b : Bool) (k : ℕ) (α : Row n ℝ) :
    Pinned D b k α ↔ rawBundleCompatible B (dir b) k α := by
  rw [rawBundleCompatible_iff_fixed,h.fixed,sign_dir]

theorem Tracks.matrix (h : Tracks D B) (b : Bool) (k : ℕ) (α : Row n ℝ) :
    Pinned D b k α ↔
      ∃ s ∈ allowedPatterns (normalizedBundleData B) (dir b) k,
        matrixCell (normalizedBundleData B) s α :=
  (h.utility _ _ _).trans (bundle_finite_matrix_representation B (dir b) k α)

theorem rawMatrix (D : Report (Fin n)) (b : Bool) (k : ℕ) :
    (∃ α, Pinned D b k α) ↔
      ∃ s ∈ allowedPatterns (normalizedBundleData (queries D)) (dir b) k,
        (unitCone (H (normalizedBundleData (queries D))) (M (normalizedBundleData (queries D)))
          (G (normalizedBundleData (queries D)).stars s)).Nonempty :=
  (exists_congr fun α => (records D).1.utility b k α).trans
    (bundle_finite_unit_LP_representation (queries D) (dir b) k)

end
end MSS.Link
#check MSS.Link.Tracks.perRow
#print axioms MSS.Link.Tracks.perRow
#check MSS.Link.Tracks.fixed
#print axioms MSS.Link.Tracks.fixed
#check MSS.Link.Tracks.common
#print axioms MSS.Link.Tracks.common
#check MSS.Link.Tracks.free
#print axioms MSS.Link.Tracks.free
#check MSS.Link.Tracks.valuation
#print axioms MSS.Link.Tracks.valuation
#check MSS.Link.Tracks.utility
#print axioms MSS.Link.Tracks.utility
#check MSS.Link.Tracks.matrix
#print axioms MSS.Link.Tracks.matrix
#check MSS.Link.rawMatrix
#print axioms MSS.Link.rawMatrix
