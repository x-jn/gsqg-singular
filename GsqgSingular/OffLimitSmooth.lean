/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OffLimitCompact

@[expose] public section

/-! # Smooth closure of sets with all spatial derivatives uniformly bounded -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace GsqgSingular.OffCenter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set Point} {g : Point → E} {x y : Point} {B : ℝ}
  {ι : Type*} {l : Filter ι} {G : ι → Point → E}
variable [FiniteDimensional ℝ E] [NeBot l] [l.IsCountablyGenerated]
  {C : ℕ → ℝ}

set_option maxRecDepth 4000
set_option maxHeartbeats 750000

/-- At each fixed order convergence of a derivative loses no compact
subsequence. The threshold for the estimates may depend on the order. -/
theorem order_limit (ho : IsOpen U) (hc : Convex ℝ U)
    (hG : ∀ᶠ i in l, ContDiffOn ℝ ∞ (G i) U)
    (hb : ∀ m : ℕ, ∀ᶠ i in l, ∀ z ∈ U, ‖iteratedFDeriv ℝ m (G i) z‖ ≤ C m)
    (hp : ∀ z ∈ U, Tendsto (fun i => G i z) l (𝓝 (g z))) (m : ℕ) :
    ContDiffOn ℝ m g U ∧ ∀ z ∈ U,
      Tendsto (fun i => iteratedFDeriv ℝ m (G i) z) l (𝓝 (iteratedFDeriv ℝ m g z)) := by
  induction m generalizing E C with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    constructor
    · intro z hz
      exact (first_limit ho hc hG (hb 1) (hb 2) hp hz).1.continuousAt.continuousWithinAt
    intro z hz
    exact ((continuousMultilinearCurryFin0 ℝ Point E).symm.continuous.tendsto _).comp (hp z hz)
  | succ m ih =>
    have hd := fun z hz => first_limit ho hc hG (hb 1) (hb 2) hp (x := z) hz
    have hs : ∀ᶠ i in l, ContDiffOn ℝ ∞ (fderiv ℝ (G i)) U :=
      hG.mono fun i hi => ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hi).2
    have hb' (k : ℕ) : ∀ᶠ i in l, ∀ z ∈ U,
        ‖iteratedFDeriv ℝ k (fderiv ℝ (G i)) z‖ ≤ C (k+1) := by
      filter_upwards [hb (k+1)] with i hi
      intro z hz
      rw [norm_iteratedFDeriv_fderiv]
      exact hi z hz
    obtain ⟨hm,ht⟩ := ih (G := fun i => fderiv ℝ (G i)) (g := fderiv ℝ g)
      (C := fun k => C (k+1)) hs hb' (fun z hz => (hd z hz).2)
    constructor
    · rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
      exact ⟨fun z hz => (hd z hz).1.differentiableWithinAt,by simp,hm⟩
    intro z hz
    simp only [iteratedFDeriv_succ_eq_comp_right]
    exact ((continuousMultilinearCurryRightEquiv' ℝ m Point E).symm.continuous.tendsto _).comp
      (ht z hz)

theorem smooth_closure (ho : IsOpen U) (hc : Convex ℝ U)
    (hG : ∀ᶠ i in l, ContDiffOn ℝ ∞ (G i) U)
    (hb : ∀ m : ℕ, ∀ᶠ i in l, ∀ z ∈ U, ‖iteratedFDeriv ℝ m (G i) z‖ ≤ C m)
    (hp : ∀ z ∈ U, Tendsto (fun i => G i z) l (𝓝 (g z))) :
    ContDiffOn ℝ ∞ g U ∧ ∀ m : ℕ, ∀ z ∈ U, ‖iteratedFDeriv ℝ m g z‖ ≤ C m := by
  refine ⟨contDiffOn_infty.mpr fun m => (order_limit ho hc hG hb hp m).1,?_⟩
  intro m z hz
  exact le_of_tendsto ((order_limit ho hc hG hb hp m).2 z hz).norm
    ((hb m).mono fun _ h => h z hz)

/-- Allow the spatial input to approach the observation point. -/
theorem order_limit_moving (ho : IsOpen U) (hc : Convex ℝ U)
    (hG : ∀ᶠ i in l, ContDiffOn ℝ ∞ (G i) U)
    (hb : ∀ m : ℕ, ∀ᶠ i in l, ∀ z ∈ U, ‖iteratedFDeriv ℝ m (G i) z‖ ≤ C m)
    (hp : ∀ z ∈ U, Tendsto (fun i => G i z) l (𝓝 (g z)))
    (hx : x ∈ U) {a : ι → Point} (ha : Tendsto a l (𝓝 x)) (m : ℕ) :
    Tendsto (fun i => iteratedFDeriv ℝ m (G i) (a i)) l (𝓝 (iteratedFDeriv ℝ m g x)) := by
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp ha).const_mul (C (m+1))
  rw [mul_zero] at ht
  have hδ : Tendsto
      (fun i => iteratedFDeriv ℝ m (G i) (a i) - iteratedFDeriv ℝ m (G i) x)
      l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [hG,hb (m+1),ha.eventually (ho.mem_nhds hx)] with i hi hi' hy
    refine hc.norm_image_sub_le_of_norm_fderiv_le
      (f := iteratedFDeriv ℝ m (G i)) (𝕜 := ℝ) ?_ ?_ hx hy
    · exact fun z hz =>
        (hi.contDiffAt (ho.mem_nhds hz)).differentiableAt_iteratedFDeriv (by simp)
    intro z hz
    rw [norm_fderiv_iteratedFDeriv]
    exact hi' z hz
  simpa only [sub_add_cancel, zero_add] using hδ.add ((order_limit ho hc hG hb hp m).2 x hx)

end GsqgSingular.OffCenter
