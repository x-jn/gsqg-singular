/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OffLimitSmooth

@[expose] public section

/-! # The closed time face and joint continuity of all spatial derivatives -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace GsqgSingular.OffCenter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {T : ℝ} {U : Set Point} {C : ℕ → ℝ} {f : ℝ → Point → E}
  {F : ℕ → ℝ → Point → E} {ι : Type*} {l : Filter ι}

set_option maxHeartbeats 750000

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem at_spatial_point (hc : ContinuousOn f.uncurry (Icc 0 T ×ˢ (univ : Set Point)))
    {τ : ι → ℝ} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hτ : Tendsto τ l (𝓝 t)) (hI : ∀ᶠ i in l, τ i ∈ Icc 0 T) (y : Point) :
    Tendsto (fun i => f (τ i) y) l (𝓝 (f t y)) := by
  have h : Tendsto (fun i => (τ i,y)) l (𝓝[Icc 0 T ×ˢ (univ : Set Point)] (t,y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hτ.prodMk_nhds tendsto_const_nhds,
      hI.mono fun _ hi => ⟨hi,mem_univ _⟩⟩
  exact (hc (t,y) ⟨ht,mem_univ _⟩).tendsto.comp h

/-- The bound at a fixed order starts at an order-dependent index, with
no dependence on time. We first pass to the trajectory at a fixed regular
time and then to the closed face, using the same bounds. -/
theorem closed_estimates (hT : 0 < T) (ho : IsOpen U) (hU : Convex ℝ U)
    (hF : ∀ n, ∀ t ∈ Ico 0 T, ContDiffOn ℝ ∞ (F n t) U)
    (hc : ContinuousOn f.uncurry (Icc 0 T ×ˢ (univ : Set Point)))
    (hp : ∀ t ∈ Ico 0 T, ∀ y ∈ U, Tendsto (fun n => F n t y) atTop (𝓝 (f t y)))
    (hb : ∀ m : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Ico 0 T, ∀ y ∈ U,
      ‖iteratedFDeriv ℝ m (F n t) y‖ ≤ C m) :
    ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (f t) U ∧
      ∀ m : ℕ, ∀ y ∈ U, ‖iteratedFDeriv ℝ m (f t) y‖ ≤ C m := by
  have hreg (t : ℝ) (ht : t ∈ Ico 0 T) : ContDiffOn ℝ ∞ (f t) U ∧
      ∀ m : ℕ, ∀ y ∈ U, ‖iteratedFDeriv ℝ m (f t) y‖ ≤ C m :=
    smooth_closure (G := fun n => F n t) ho hU (Eventually.of_forall fun n => hF n t ht)
      (fun m => (hb m).mono fun _ h => h t ht) (hp t ht)
  intro t ht
  rcases ht.2.eq_or_lt with he|hlt
  · subst t
    have hi : ∀ᶠ s in 𝓝[<] T, s ∈ Ico 0 T := Ico_mem_nhdsLT hT
    refine smooth_closure (G := f) (l := 𝓝[<] T) ho hU
      (hi.mono fun s hs => (hreg s hs).1) (fun m => hi.mono fun s hs => (hreg s hs).2 m) ?_
    intro y _
    exact at_spatial_point (τ := id) hc ht (tendsto_id.mono_left nhdsWithin_le_nhds)
      (hi.mono fun _ hs => Ico_subset_Icc_self hs) y
  · exact hreg t ⟨ht.1,hlt⟩

/-- Every parameter limit, including time approaching the closed face,
preserves convergence of the spatial derivatives at a moving point. -/
theorem joint_limit [NeBot l] [l.IsCountablyGenerated]
    (ho : IsOpen U) (hU : Convex ℝ U)
    (hc : ContinuousOn f.uncurry (Icc 0 T ×ˢ (univ : Set Point)))
    (he : ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (f t) U ∧
      ∀ m : ℕ, ∀ y ∈ U, ‖iteratedFDeriv ℝ m (f t) y‖ ≤ C m)
    {τ : ι → ℝ} {t : ℝ} {a : ι → Point} {x : Point}
    (ht : t ∈ Icc 0 T) (hx : x ∈ U) (hτ : Tendsto τ l (𝓝 t))
    (hI : ∀ᶠ i in l, τ i ∈ Icc 0 T) (ha : Tendsto a l (𝓝 x)) (m : ℕ) :
    Tendsto (fun i => iteratedFDeriv ℝ m (f (τ i)) (a i)) l
      (𝓝 (iteratedFDeriv ℝ m (f t) x)) :=
  order_limit_moving (G := fun i => f (τ i)) (C := C) ho hU
    (hI.mono fun _ h => (he _ h).1)
    (fun k => hI.mono fun _ h => (he _ h).2 k)
    (fun y _ => at_spatial_point hc ht hτ hI y) hx ha m

end GsqgSingular.OffCenter
