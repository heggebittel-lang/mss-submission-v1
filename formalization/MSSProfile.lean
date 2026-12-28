import MSSGridExact
namespace MSS.Variation
open PL
noncomputable section

def profile (a x k : ℝ) : List (ℝ × ℝ) → List ℝ
  | [] => [k]
  | b::l => let d := (b.2-x)/(b.1-a); d :: profile b.1 b.2 d l

def tailSlope (a x k : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => k
  | b::l => tailSlope b.1 b.2 ((b.2-x)/(b.1-a)) l

theorem grid_split {a b : ℝ} {u v : List ℝ} (h : Grid a (u ++ b::v)) :
    Grid a (u++[b]) ∧ Grid b v ∧ (∀ t ∈ u++[b], t ≤ b) := by
  induction u generalizing a with
  | nil => exact ⟨⟨h.1,trivial⟩,h.2,by simp⟩
  | cons c u ih =>
    obtain ⟨p,q,r⟩ := ih h.2
    refine ⟨⟨h.1,p⟩,q,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|e
    · exact ((grid_pair p).2 b (by simp)).le
    exact r t e

theorem refinedProfile (a x k : ℝ) (ps : List (ℝ × ℝ)) (hp : 0 < k)
    (strict : strictPoints a x ps) (s : List ℝ) (g : Grid a s)
    (covers : ∀ p ∈ ps, p.1 ∈ s) (previous : ℝ) :
    steps previous (slopes (interpolate a x k ps) a s ++ [tailSlope a x k ps]) =
      steps previous (profile a x k ps) := by
  induction ps generalizing a x k s previous with
  | nil =>
    have e := affineSlopes (affinePiece a x k) s a k g (fun b _ => by simp [affinePiece])
    rw [show interpolate a x k [] = affinePiece a x k from rfl,e]
    change steps previous (List.replicate s.length k ++ [k]) = steps previous [k]
    rw [show List.replicate s.length k ++ [k] = List.replicate (s.length+1) k by
      rw [List.replicate_add]; rfl]
    simpa using repeatInitial previous k s.length []
  | cons b ps ih =>
    obtain ⟨u,v,rfl⟩ := List.append_of_mem (covers b (by simp))
    obtain ⟨gu,gv,le⟩ := grid_split g
    let d := (b.2-x)/(b.1-a)
    have dp : 0 < d := div_pos (sub_pos.mpr strict.2.1) (sub_pos.mpr strict.1)
    let L := interpolate a x k (b::ps)
    let M := interpolate b.1 b.2 d ps
    have ea : L a = affinePiece a x d a := by simp [L,interpolate,spliceAt,strict.1.le,d]
    have up (t : ℝ) (e : t ∈ u++[b.1]) : L t = affinePiece a x d t := by
      simp [L,interpolate,spliceAt,le t e,d]
    have left := (slopesSame L (affinePiece a x d) a _ ea up).trans
      (affineSlopes (affinePiece a x d) _ a d gu (fun t _ => by unfold affinePiece; ring))
    have atB : L b.1 = M b.1 := by
      rw [up b.1 (by simp),affinePiece_right _ _ _ _ strict.1]
      exact (interpolate_spec _ _ _ _ dp strict.2.2).2.2.1.symm
    have right := slopesSame L M b.1 v atB (fun t e => by
      have l := (grid_pair gv).2 t e
      simp [L,M,d,interpolate,spliceAt,l.not_ge])
    have rest : ∀ p ∈ ps, p.1 ∈ v := by
      intro p e
      have l := (strictPoints_all_gt _ _ _ strict.2.2 p e).1
      rcases List.mem_append.mp (covers p (by simp [e])) with z|z
      · exact (l.not_ge (le _ (List.mem_append_left _ z))).elim
      rcases List.mem_cons.mp z with h|h
      · exact (l.ne h.symm).elim
      exact h
    change steps previous (slopes L a (u++b.1::v) ++ [tailSlope b.1 b.2 d ps]) =
      steps previous (d :: profile b.1 b.2 d ps)
    rw [slopesAppend L u v a b.1,left,right,List.append_assoc]
    simp only [List.length_append,List.length_singleton,repeatInitial,steps]
    rw [ih b.1 b.2 d dp strict.2.2 v gv rest d]

end
end MSS.Variation

