import MSSGeometric

/-! The full bundle lattice, including unobserved bundles.
The geometric schedule has strictly decreasing marginals whenever
the background grows strictly and the ratio lies in (0,1/2). -/
namespace MSS.Geometric
open Filter Real PL Utility
noncomputable section

theorem gapBounds (R : ℝ) (p : 0 < R) (h : R < 1/2)
    {a b c d : ℕ} (ab : a < b) (ac : a < c) :
    Z R d - Z R b < R^b/(1-R) ∧ R^b/(1-R) < R^a ∧ R^a ≤ Z R c - Z R a := by
  have u : 0 < 1-R := by linarith
  refine ⟨(lt_div_iff₀ u).mpr ?_,(div_lt_iff₀ u).mpr ?_,?_⟩
  · unfold Z
    nlinarith [geom_sum_mul R d, geom_sum_mul R b, pow_pos p d]
  · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le ab
    rw [e,pow_add,pow_succ]
    have v : R^k ≤ 1 := pow_le_one₀ p.le (by linarith)
    calc
      _ ≤ R^a * R := mul_le_of_le_one_right (by positivity) v
      _ < _ := mul_lt_mul_of_pos_left (by linarith) (pow_pos p _)
  have f := (increasing p).monotone (show a+1 ≤ c from ac)
  rw [Z,Finset.sum_range_succ] at f
  unfold Z at *
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Finset ι → ℝ}

def r (W : Finset ι → ℝ) (S : Finset ι) := rank (Finset.univ.image W) (W S)
def menu (W : Finset ι → ℝ) (R : ℝ) (S : Finset ι) := Z R (r W S)

theorem rankOrder (h : Inc W) (z : W ∅ = 0) {S T : Finset ι} (l : W S < W T) :
    r W S < r W T := by
  have p := Space.incMono h (Finset.empty_subset S)
  rw [z] at p
  exact ranked (Finset.mem_image.mpr ⟨S,Finset.mem_univ _,rfl⟩) p l

theorem smallerMarginal (g : Inc W) (z : W ∅ = 0) {R : ℝ} (p : 0 < R)
    (u : R < 1/2) (i : ι) {S T : Finset ι} (h : S ⊂ T) (nt : i ∉ T) :
    Marg (menu W R) i T < R^(r W T)/(1-R) ∧
    R^(r W T)/(1-R) < R^(r W S) ∧ R^(r W S) ≤ Marg (menu W R) i S := by
  obtain ⟨j,m,n⟩ := Finset.not_subset.mp h.2
  have l := (g _ _ n).trans_le (Space.incMono g (Finset.insert_subset m h.1))
  exact gapBounds R p u (d := r W (insert i T)) (rankOrder g z l)
    (rankOrder g z (g i S (fun f => nt (h.1 f))))

theorem geometricGain (g : Inc W) (z : W ∅ = 0) {R : ℝ} (p : 0 < R)
    (u : R < 1/2) : Gain 0 (menu W R) := by
  have pos (i : ι) (S) (n : i ∉ S) : 0 < Marg (menu W R) i S :=
    sub_pos.mpr (increasing p (rankOrder g z (g _ _ n)))
  refine ⟨by simp [menu,r,z,rankZero,Z],pos,?_,fun i S n => by rw [zero_mul]; exact (pos i S n).le⟩
  intro i S T st nt
  by_cases t : T ⊆ S
  · rw [Finset.Subset.antisymm st t]
  obtain ⟨a,b,c⟩ := smallerMarginal g z p u i ⟨st,t⟩ nt
  exact (a.trans b).le.trans c

theorem bundleSchedule (D : Report ι) {L : ι → ℝ → ℝ}
    (z : W ∅ = 0) (i : Inc W) (m : ∀ j, Loss (L j))
    (o : ∀ j S t, D.asks j S t → L j t = W S) :
    ∀ᶠ k : ℝ in atTop, 0 < exp (-k) ∧ exp (-k) < 1/2 ∧
      Gain 0 (menu W (exp (-k))) ∧ Realized D (menu W (exp (-k))) (fun _ => -1) := by
  have r0 : (0:ℝ) ∈ Finset.univ.image W := Finset.mem_image.mpr ⟨∅,Finset.mem_univ _,z⟩
  obtain ⟨M,l,e⟩ := fitRanks D r0 m (by
    intro j S t b
    exact Finset.mem_image.mpr ⟨S,Finset.mem_univ _,(o _ _ _ b).symm⟩)
  filter_upwards [eventually_gt_atTop (1:ℝ),Space.simultaneous D (σ := -1) (.inr rfl) l] with k hk q
  have u : exp (-k) < 1/2 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [add_one_le_exp k])
  have g := geometricGain i z (exp_pos _) u
  refine ⟨exp_pos _,u,g,?_⟩
  let d := Space.scale (-1) k 1
  have dp : 0 < d := by
    simpa [Space.zero,d] using Space.increasing (σ := -1) (.inr rfl)
      (zero_lt_one.trans hk) zero_lt_one
  have a := Interval.rescale 0 g dp
  have f : FiniteFit D (fun S => d * menu W (exp (-k)) S) (fun _ => -1) := by
    refine ⟨fun j t => Space.scale (-1) k (M j t),?_,q⟩
    intro j S t b
    simp only [e _ _ _ b,o _ _ _ b,schedule,mul_neg_one]
    rfl
  have b := ((full D _ (fun a' S h => sub_pos.mp (a.pos a' S h)) a.zero).mp f).scale
    (inv_pos.mpr dp)
  simpa only [inv_mul_cancel_left₀ dp.ne'] using b

end
end MSS.Geometric
#check MSS.Geometric.gapBounds
#print axioms MSS.Geometric.gapBounds
#check MSS.Geometric.smallerMarginal
#print axioms MSS.Geometric.smallerMarginal
#check MSS.Geometric.geometricGain
#print axioms MSS.Geometric.geometricGain
#check MSS.Geometric.bundleSchedule
#print axioms MSS.Geometric.bundleSchedule
