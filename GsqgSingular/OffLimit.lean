/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OffLimitWord
public import GsqgSingular.OffLimitTraces

@[expose] public section

/-! # Spatial smoothness off the origin through the terminal time -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace GsqgSingular.OffCenter

variable {T : ℝ} {F : ℕ → Path} {f : Path}

set_option maxHeartbeats 860000

/-- Pointwise convergence of values at the open times suffices.
The approximating sequence requires no time derivatives or endpoint
bounds. All spatial derivatives at the closed face are proved to exist. -/
theorem terminal_smooth (hT : 0 < T)
    (hF : ∀ n, ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (F n t))
    (hc : ContinuousOn f.uncurry (Icc 0 T ×ˢ (univ : Set Point)))
    (hp : ∀ t ∈ Ico 0 T, ∀ y, Tendsto (fun n => F n t y) atTop (𝓝 (f t y)))
    (hb : LocalBounds T F) : SpatiallySmooth T f := by
  have hloc (x : Point) (hx : x ∉ range lattice) :
      ∃ r > 0, ∃ C : ℕ → ℝ, ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (f t) (ball x r) ∧
      ∀ m : ℕ, ∀ y ∈ ball x r, ‖iteratedFDeriv ℝ m (f t) y‖ ≤ C m := by
    obtain ⟨r,hr,C,h⟩ := hb.operators hF hx
    exact ⟨r,hr,C,closed_estimates (F := F) hT isOpen_ball (convex_ball x r)
      (fun n t ht => (hF n t ht).contDiffOn) hc (fun t ht y _ => hp t ht y) h⟩
  constructor
  · intro t ht x hx
    obtain ⟨r,hr,_,h⟩ := hloc x hx
    exact (h t ht).1.contDiffAt (ball_mem_nhds x hr)
  intro m z hz
  obtain ⟨r,hr,C,h⟩ := hloc z.2 hz.2
  let Ω := Icc (0:ℝ) T ×ˢ (range lattice)ᶜ
  have hne : (𝓝[Ω] z).NeBot := nhdsWithin_neBot_of_mem hz
  have hi : ∀ᶠ p in 𝓝[Ω] z, p.1 ∈ Icc 0 T := by
    filter_upwards [self_mem_nhdsWithin] with p hp'
    exact hp'.1
  exact joint_limit (τ := Prod.fst) (a := Prod.snd) (l := 𝓝[Ω] z)
    isOpen_ball (convex_ball z.2 r) hc h hz.1 (mem_ball_self hr)
    ((continuous_fst.tendsto z).mono_left nhdsWithin_le_nhds) hi
    ((continuous_snd.tendsto z).mono_left nhdsWithin_le_nhds) m

end GsqgSingular.OffCenter
