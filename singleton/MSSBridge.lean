import MSSBudget
import MSSCompletion

namespace MSS.Singleton
open Kodd Kodd.OrderedReport
variable {n : ℕ} {ι : Type} [Fintype ι]

def entry (s : Star n ℝ) (t : ℝ) (c : Row n ℝ) :=
  ∃ k ∈ s.knots, k.threshold = t ∧ c ∈ k.sources

private theorem transferRow (s v : Star n ℝ) (j : s.target = v.target)
    (ord : increasingFrom 0 (s.knots.map Knot.threshold))
    (ord' : increasingFrom 0 (v.knots.map Knot.threshold))
    (rep : ∀ k ∈ s.knots, k.rep ∈ k.sources)
    (rep' : ∀ k ∈ v.knots, k.rep ∈ k.sources)
    (e : ∀ t c, entry s t c ↔ entry v t c)
    (α : Row n ℝ) (τ : Ori) (K : ℕ) (ht : ties s α)
    (hi : increasingFrom 0 (gainValues s α)) (hc : reversalAtMost τ K (curvature s α)) :
    ties v α ∧ increasingFrom 0 (gainValues v α) ∧ reversalAtMost τ K (curvature v α) := by
  have nd := ((increasingFrom_iff _ _).mp ord).2.nodup
  have link (a : Knot n ℝ) (ha : a ∈ s.knots) (b : Knot n ℝ) (hb : b ∈ v.knots)
      (eq : a.threshold = b.threshold) (c : Row n ℝ) (h : c ∈ b.sources) :
      rowEval c α = rowEval a.rep α := by
    obtain ⟨k,hk,ek,r⟩ := (e b.threshold c).mpr ⟨b,hb,rfl,h⟩
    have ke : k = a := List.inj_on_of_nodup_map nd hk ha (ek.trans eq.symm)
    subst k
    exact ht a ha c r
  have tie : ties v α := by
    intro b hb c h
    obtain ⟨a,ha,eq,_⟩ := (e b.threshold c).mpr ⟨b,hb,rfl,h⟩
    exact (link a ha b hb eq c h).trans (link a ha b hb eq _ (rep' b hb)).symm
  let r (p q : ℝ × ℝ) := p.1 < q.1
  let _ : Std.Antisymm r := ⟨fun _ _ u w => (lt_asymm u w).elim⟩
  let _ : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  have ps : (s.points α).Pairwise r := by
    simpa only [Star.points,List.pairwise_map] using
      (List.pairwise_map.mp ((increasingFrom_iff _ _).mp ord).2)
  have pv : (v.points α).Pairwise r := by
    simpa only [Star.points,List.pairwise_map] using
      (List.pairwise_map.mp ((increasingFrom_iff _ _).mp ord').2)
  have eq : s.points α = v.points α := by
    apply ps.eq_of_mem_iff pv
    intro p
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      obtain ⟨b,hb,f,_⟩ := (e a.threshold a.rep).mp ⟨a,ha,rfl,rep a ha⟩
      exact List.mem_map.mpr ⟨b,hb,Prod.ext f (link a ha b hb f.symm _ (rep' b hb))⟩
    · intro h
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      obtain ⟨a,ha,f,_⟩ := (e b.threshold b.rep).mpr ⟨b,hb,rfl,rep' b hb⟩
      exact List.mem_map.mpr ⟨a,ha,Prod.ext f (link a ha b hb f _ (rep' b hb)).symm⟩
  obtain ⟨a,b⟩ := star_grid_base_and_curvature s α eq
  obtain ⟨c,d⟩ := star_grid_base_and_curvature v α rfl
  rw [a] at hi
  rw [b,j] at hc
  exact ⟨tie,c.symm ▸ hi,d.symm ▸ hc⟩

variable (S : Support n ι) (a : ι → ℝ) (ha : ∀ i, 0 < a i)
  (E : Finset (CompensationArc n)) (b : CompensationArc n → ℝ) (hb : ∀ x ∈ E, 0 < b x)
  (im : ∀ x, x ∈ E ↔ ∃ i, S.arc i = x) (agree : ∀ i, b (S.arc i) = a i)

include im agree in
theorem sameFit (τ : Ori) (K : ℕ) (α : Row n ℝ) :
    fixedAt (S.normalize a ha).toData τ K α ↔ fixedAt (singletonData E b hb) τ K α := by
  let D := (S.normalize a ha).toData
  let R := singletonData E b hb
  have eq (s v : Star n ℝ) (hs : s ∈ D.stars) (hv : v ∈ R.stars)
      (j : s.target = v.target) (z : ℝ) (c : Row n ℝ) : entry s z c ↔ entry v z c := by
    obtain ⟨st,hs0,rfl⟩ := List.mem_map.mp hs
    change st ∈ (List.finRange n).map (S.star a ha) at hs0
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs0
    change i = v.target at j
    constructor
    · rintro ⟨k,hk,rfl,hc⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
      obtain ⟨e,he,ht,hr⟩ := (S.sources a ha i p hp y).mp (Finset.mem_toList.mp hy)
      obtain ⟨w,hw,q,hq,hj,hz,h⟩ := singletonData_observes E b hb (S.arc e)
        ((im _).mpr ⟨e,rfl⟩)
      have wv : w = v := List.inj_on_of_nodup_map (normalizedBundleData_unique _) hw hv
        (hj.trans (he.trans j))
      subst w
      exact ⟨q,hq,hz.trans ((agree e).trans ht),by rw [← hr]; exact h⟩
    · rintro ⟨k,hk,rfl,hc⟩
      obtain ⟨x,hx,hj,hz,rfl⟩ := singletonData_source_of_row E b hb v hv k hk c hc
      obtain ⟨e,rfl⟩ := (im x).mp hx
      obtain ⟨p,hp,hy,ht⟩ := S.observes a ha e
      have ie : S.target e = i := (j.trans hj).symm
      rw [ie] at hp
      exact ⟨p.toKnot,List.mem_map.mpr ⟨p,hp,rfl⟩,ht.trans ((agree e).symm.trans hz.symm),
        List.mem_map.mpr ⟨S.source e,Finset.mem_toList.mpr hy,rfl⟩⟩
  have ord : orderedThresholds D := by
    intro s hs
    obtain ⟨st,_,rfl⟩ := List.mem_map.mp hs
    exact ordered_threshold_order st
  have ord' : orderedThresholds R := normalizedBundleData_ordered _
  have rep : representativesRecorded D := ordered_representatives_recorded _
  have rep' : representativesRecorded R := normalizedBundleData_reps _
  have left (s : Star n ℝ) (hs : s ∈ D.stars) : ∃ v ∈ R.stars, s.target = v.target :=
    ⟨_,groupStar_mem _ s.target,rfl⟩
  have right (v : Star n ℝ) (hv : v ∈ R.stars) : ∃ s ∈ D.stars, s.target = v.target :=
    ⟨_,List.mem_map.mpr ⟨_,S.star_mem a ha v.target,rfl⟩,rfl⟩
  constructor
  · intro h
    have ok (v : Star n ℝ) (hv : v ∈ R.stars) : ties v α ∧ increasingFrom 0 (gainValues v α) ∧ reversalAtMost τ K (curvature v α) := by
      obtain ⟨s,hs,j⟩ := right v hv
      exact transferRow s v j (ord s hs) (ord' v hv) (rep s hs) (rep' v hv) (eq s v hs hv j)
        α τ K (h.1.2 s hs).1 (h.1.2 s hs).2 (h.2 s hs)
    exact ⟨⟨h.1.1,fun v hv => ⟨(ok v hv).1,(ok v hv).2.1⟩⟩,fun v hv => (ok v hv).2.2⟩
  · intro h
    have ok (s : Star n ℝ) (hs : s ∈ D.stars) : ties s α ∧ increasingFrom 0 (gainValues s α) ∧ reversalAtMost τ K (curvature s α) := by
      obtain ⟨v,hv,j⟩ := left s hs
      exact transferRow v s j.symm (ord' v hv) (ord s hs) (rep' v hv) (rep s hs)
        (fun z c => (eq s v hs hv j z c).symm) α τ K (h.1.2 v hv).1 (h.1.2 v hv).2 (h.2 v hv)
    exact ⟨⟨h.1.1,fun s hs => ⟨(ok s hs).1,(ok s hs).2.1⟩⟩,fun s hs => (ok s hs).2.2⟩
end MSS.Singleton
#check MSS.Singleton.sameFit
#print axioms MSS.Singleton.sameFit
