/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OffLimitPair
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section

/-! # Convergence of the spatial derivatives of the approximating sequence -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace GsqgSingular.OffCenter

variable {T : ℝ} {f : Path} {F : ℕ → Path}

set_option maxHeartbeats 850000
set_option maxRecDepth 4000

private theorem order_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → Point → E} (hg : ContDiffOn ℝ ∞ g.uncurry (Icc 0 T ×ˢ (univ : Set Point)))
    (m : ℕ) : ContinuousOn (fun z : ℝ × Point => iteratedFDeriv ℝ m (g z.1) z.2)
      (Icc 0 T ×ˢ (univ : Set Point)) := by
  induction m generalizing E with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ Point E).symm.continuous.comp_continuousOn
      hg.continuousOn
  | succ m ih =>
    have hd := ContDiffOn.fderiv_right (f := g) (n := ∞) isOpen_univ (hg.of_le (by simp))
    simp only [iteratedFDeriv_succ_eq_comp_right]
    exact (continuousMultilinearCurryRightEquiv' ℝ m Point E).symm.continuous.comp_continuousOn
      (ih (g := fun t => fderiv ℝ (g t)) hd)

private theorem slab_slice (hg : ContDiffOn ℝ ∞ f.uncurry (Icc 0 T ×ˢ (univ : Set Point)))
    {t : ℝ} (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (f t) :=
  contDiffOn_univ.mp (hg.comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hx => ⟨ht,hx⟩))

theorem LocalBounds.closed_operators (hb : LocalBounds T F) (hT : 0 < T)
    (hF : ∀ n, ContDiffOn ℝ ∞ (F n).uncurry (Icc 0 T ×ˢ (univ : Set Point)))
    {x : Point} (hx : x ∉ range lattice) :
    ∃ r > 0, ∃ C : ℕ → ℝ, ∀ m : ℕ, ∀ᶠ n in atTop,
      ∀ t ∈ Icc 0 T, ∀ y ∈ ball x r, ‖iteratedFDeriv ℝ m (F n t) y‖ ≤ C m := by
  obtain ⟨r,hr,C,h⟩ := hb.operators
    (fun n _ ht => slab_slice (hF n) (Ico_subset_Icc_self ht)) hx
  refine ⟨r,hr,C,fun m => ?_⟩
  filter_upwards [h m] with n hn
  intro t ht y hy
  rcases ht.2.eq_or_lt with he|hlt
  · subst t
    have hi : ∀ᶠ s in 𝓝[<] T, s ∈ Ico 0 T := Ico_mem_nhdsLT hT
    have hd := at_spatial_point (f := fun t => iteratedFDeriv ℝ m (F n t)) (τ := id)
      (order_smooth (hF n) m) ht (tendsto_id.mono_left nhdsWithin_le_nhds)
      (hi.mono fun _ hs => Ico_subset_Icc_self hs) y
    exact le_of_tendsto hd.norm (hi.mono fun s hs => hn s hs y hy)
  · exact hn t ⟨ht.1,hlt⟩ y hy

/-- If the finite solutions converge in value uniformly through the
terminal face, then every spatial derivative converges uniformly on
closed time slabs times compact subsets of the regular locus. -/
theorem uniform_slab (hT : 0 < T)
    (hF : ∀ n, ContDiffOn ℝ ∞ (F n).uncurry (Icc 0 T ×ˢ (univ : Set Point)))
    (hc : ContinuousOn f.uncurry (Icc 0 T ×ˢ (univ : Set Point)))
    (hp : TendstoUniformlyOn (fun n => (F n).uncurry) f.uncurry atTop
      (Icc 0 T ×ˢ (univ : Set Point))) (hb : LocalBounds T F)
    {K : Set Point} (hK : IsCompact K) (hk : K ⊆ (range lattice)ᶜ) (m : ℕ) :
    TendstoUniformlyOn (fun n (z : ℝ × Point) => iteratedFDeriv ℝ m (F n z.1) z.2)
      (fun z : ℝ × Point => iteratedFDeriv ℝ m (f z.1) z.2)
      atTop (Icc 0 T ×ˢ K) := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_Icc.prod hK),
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have hf := terminal_smooth hT (fun n _ ht => slab_slice (hF n) (Ico_subset_Icc_self ht))
    hc (fun t ht y => hp.tendsto_at (show (t,y) ∈ Icc 0 T ×ˢ (univ : Set Point) from
      ⟨Ico_subset_Icc_self ht,trivial⟩)) hb
  obtain ⟨r,hr,C,h⟩ := hb.closed_operators hT hF (hk hz.2)
  let S := Icc (0:ℝ) T ×ˢ K
  let l : Filter (ℕ × ℝ × Point) := atTop ×ˢ 𝓝[S] z
  have hn : (𝓝[S] z).NeBot := nhdsWithin_neBot_of_mem hz
  have h₀ : Tendsto Prod.fst l atTop := tendsto_fst
  have h₁ : Tendsto Prod.snd l (𝓝[S] z) := tendsto_snd
  have h₂ : Tendsto Prod.snd l (𝓝 z) := h₁.mono_right nhdsWithin_le_nhds
  have htime : ∀ᶠ p in l, p.2.1 ∈ Icc 0 T :=
    (h₁.eventually self_mem_nhdsWithin).mono fun _ h => h.1
  have hu : TendstoUniformlyOn (fun p : ℕ × ℝ × Point => (F p.1).uncurry)
      f.uncurry l (Icc 0 T ×ˢ (univ : Set Point)) := fun V hV => h₀.eventually (hp V hV)
  have hlim (y : Point) : Tendsto (fun p => F p.1 p.2.1 y) l (𝓝 (f z.1 y)) := by
    have hy : Tendsto (fun p => (p.2.1,y)) l
        (𝓝[Icc 0 T ×ˢ (univ : Set Point)] (z.1,y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨((continuous_fst.tendsto z).comp h₂).prodMk_nhds tendsto_const_nhds,
        htime.mono fun _ ht => ⟨ht,trivial⟩⟩
    exact hu.tendsto_comp (hc (z.1,y) ⟨hz.1,trivial⟩) hy
  have hright := order_limit_moving (G := fun p => F p.1 p.2.1) (l := l)
    (g := f z.1) (C := C) isOpen_ball (convex_ball z.2 r)
    (htime.mono fun p ht => (slab_slice (hF p.1) ht).contDiffOn)
    (fun k => ((h₀.eventually (h k)).and htime).mono fun p h => h.1 p.2.1 h.2)
    (fun y _ => hlim y) (mem_ball_self hr) ((continuous_snd.tendsto z).comp h₂) m
  have hleft := (((hf.2 m).mono (Set.prod_mono_right hk)) z hz).tendsto.comp h₁
  exact (hleft.prodMk_nhds hright).mono_right (nhds_le_uniformity _)

end GsqgSingular.OffCenter
