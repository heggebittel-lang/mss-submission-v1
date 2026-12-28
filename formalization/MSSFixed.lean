import MSSFourMin
namespace MSS.PL
open Three Set
variable {ι : Type} [DecidableEq ι] [Fintype ι] {γ : ℝ}

def Fixed (D : Report ι) (γ σ : ℝ) :=
  ∃ W, Gain γ W ∧ Realized D W (fun _ => σ)

theorem fixed_curve (D : Report ι) (γ σ : ℝ) :
    Fixed D γ σ ↔ ∃ W L, Gain γ W ∧ CurveFit D W (fun _ => σ) L := by
  constructor
  · rintro ⟨W,h,k⟩
    obtain ⟨L,l⟩ := (shared _ _ _).mp ((full D _ (fun i S hi => sub_pos.mp (h.pos i S hi))
      h.zero).mpr k)
    exact ⟨W,L,h,l⟩
  · rintro ⟨W,L,h,k⟩
    exact ⟨W,h,(full D _ (fun i S hi => sub_pos.mp (h.pos i S hi)) h.zero).mp
      ((shared D _ _).mpr ⟨L,k⟩)⟩

theorem depthOne (D : Report ι) (h : Permitted D γ False)
    (s : ∀ j, (D.nodes j).length ≤ 1) (σ : ℝ) : Fixed D γ σ := by
  obtain ⟨W,L,k,m,o⟩ := h
  refine ⟨W,k,(full D _ (fun i S hi => sub_pos.mp (k.pos i S hi)) k.zero).mp ⟨L,o,?_⟩⟩
  intro j
  refine ⟨strict_of_loss (m j).1 0 0 le_rfl (m j).1.2.2.1 _ (D.sorted j (L j)) ?_,?_⟩
  · intro p hp
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
    rfl
  have hj := s j
  match e : D.nodes j with
  | [] => trivial
  | [_] => exact ⟨le_rfl,trivial⟩
  | _::_::_ => simp [e] at hj

theorem fixedLower (D : Report ι) (hu : γ ≤ 1) (h : Permitted D γ False)
    (hq : D.support.card ≤ 2) (σ : ℝ) : Fixed D γ σ := by
  by_cases s : ∀ j, (D.nodes j).length ≤ 1
  · exact depthOne D h s σ
  push Not at s
  obtain ⟨j,hj⟩ := s
  obtain ⟨a,b,ps,e⟩ : ∃ a b ps, D.nodes j = a::b::ps := by
    match h : D.nodes j with
    | a::b::ps => exact ⟨a,b,ps,rfl⟩
    | [] | [_] => simp [h] at hj
  obtain ⟨W,L,k,m,o⟩ := h
  have t := D.sorted j (L j)
  rw [e] at t
  simp only [List.map_cons,Times] at t
  obtain ⟨pa,ab,_⟩ := t
  obtain ⟨S,i⟩ := (D.cover j a).mp (by simp [e])
  obtain ⟨T,u⟩ := (D.cover j b).mp (by simp [e])
  have x := (m j).1.2.1 pa.le (pa.trans ab).le ab
  rw [o j S a i,o j T b u] at x
  have n : ¬ T ⊆ S := fun z => x.not_ge (Adjust.mono k z)
  have ne : S ≠ T := by intro z; subst T; exact n (by simp)
  have eq : ({(j,S),(j,T)} : Finset _) = D.support := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact (D.mem _ _).mpr ⟨_,i⟩
      exact (D.mem _ _).mpr ⟨_,u⟩
    simpa [ne] using hq
  obtain ⟨V,hv,vs,vt⟩ := Adjust.two pa ab (D.legal _ _ _ i).1 n
  apply (fixed_curve D γ σ).mpr
  refine ⟨V,fun _ => id,Adjust.relax hv hu,fun _ => ⟨⟨continuous_id.continuousOn,
    strictMono_id.strictMonoOn _,rfl,fun M => ⟨max M 0+1,by linarith [le_max_right M 0],
      by simp only [id]; linarith [le_max_left M 0]⟩⟩,?_⟩,?_⟩
  · simpa [affinePiece] using (affine_conv σ 0 0 1).subset (subset_univ _) (convex_Ici (0:ℝ))
  intro j' S' t' h'
  have hh := (D.mem j' S').mpr ⟨_,h'⟩
  rw [← eq] at hh
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (D.unique _ _ _ _ h' i).trans vs.symm
  exact (D.unique _ _ _ _ h' u).trans vt.symm

theorem twoGoods (D : Report (Fin 2)) (h : Permitted D γ False) (σ : ℝ) :
    Fixed D γ σ := by
  apply depthOne D h _ σ
  intro j
  match e : D.nodes j with
  | [] | [_] => simp
  | a::b::ps =>
    have t := D.sorted j id
    rw [e] at t
    simp only [List.map_cons,Times] at t
    obtain ⟨S,i⟩ := (D.cover j a).mp (by simp [e])
    obtain ⟨T,u⟩ := (D.cover j b).mp (by simp [e])
    obtain ⟨⟨p,hp⟩,ns,_⟩ := D.legal _ _ _ i
    obtain ⟨⟨q,hq⟩,nt,_⟩ := D.legal _ _ _ u
    have pn : p ≠ j := fun h => ns (h ▸ hp)
    have qn : q ≠ j := fun h => nt (h ▸ hq)
    have eq : S = T := by
      ext z
      constructor
      · intro hz
        have zn : z ≠ j := fun h => ns (h ▸ hz)
        rwa [show z = q by omega]
      intro hz
      have zn : z ≠ j := fun h => nt (h ▸ hz)
      rwa [show z = p by omega]
    subst T
    exact (t.2.1.ne (D.unique _ _ _ _ i u)).elim
end MSS.PL
