/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepWaveLine
public import GsqgSingular.PropagatorWaveClassical

@[expose] public section

/-!
# The stronger initial bound for the principal orbit

The doubled window gives the factor exp(-2 c₀ L) already at the
energy level. Only the starting line is lifted to arbitrary order.
In particular this estimate uses one threshold for all initial jets
of the same classical graph.
-/

noncomputable section

set_option maxHeartbeats 800000

namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Horizontal (value)
open Band (Scales density)
open FirstScale (growth duration)
open scoped RealInnerProductSpace

variable {α ε R a f δ r₀ L c₀ : ℝ} {φ : ℝ → ℝ}
    [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

/-- A nonzero terminal projection excludes a zero at any time, including
both endpoints. -/
theorem principal_ne_zero (S : Schedule a 0 δ)
    {P : Graph (density φ) →L[ℝ] Graph (density φ)} {Y : Graph (density φ)}
    {g : FullGraph (density φ)} {X : ℝ → FullGraph (density φ)} {F : ℝ → ℝ → ℂ}
    (ha : a ≤ 0) (hg : g ≠ 0) (hr : r₀ ≠ 0)
    (hX : S.GraphPrincipal σ w.bump.profile zero_le_one P Y g r₀ X)
    (hF : w.ClassicalGraph S 1 X F) (t : ℝ) (ht : t ∈ Icc a 0) : X t ≠ 0 := by
  have h₀ : X 0 ≠ 0 := by
    intro he
    have hp := hX.terminal
    rw [he,map_zero] at hp
    exact smul_ne_zero hr hg hp.symm
  obtain ⟨U,hu,hU⟩ := hF.lift 0
  have hA := w.jetField_continuousOn S 0 1
  have hs := left_mem_Icc.mpr ha
  have hh := solves_unique hA intervalIntegrable_const hs hu (flow_solves hA hs (U a))
  have he (r : ℝ) (hr' : r ∈ Icc a 0) : U r = flow hA a r (U a) := hh hr'
  have hn : U a ≠ 0 := by
    intro hz
    apply h₀
    rw [← (hU 0 (right_mem_Icc.mpr ha)).1,he _ (right_mem_Icc.mpr ha),hz,map_zero,map_zero]
  intro hz
  have ht' : U t = 0 := w.embed_injective 0
    ((hU t ht).1.trans (hz.trans (map_zero _).symm))
  exact flow_ne_zero hA hs ht hn ((he _ ht).symm.trans ht')

omit [IsProbabilityMeasure (density φ)] in
theorem double_radius (hf : 0 < f) (hL : 0 < L) (c₀ : ℝ) :
    radius (f*scaleMu L) ((L^78)⁻¹) (-2*duration c₀ f L) =
      (L^78)⁻¹ * Real.exp (-2*c₀*L) := by
  have hg : 0 < growth f L := div_pos hf (pow_pos hL _)
  rw [radius,← growth_eq,duration,mul_left_comm (growth f L) (-2),
    mul_div_cancel₀ _ hg.ne',mul_assoc (-2)]

theorem principal_sharp (E : ℝ) :
    ∃ d : ℕ → ℕ, ∀ᶠ L : ℝ in atTop, ∀ {f : ℝ} {x y : Band.Space (density φ)},
      Tuned (density φ) (α-1) R (scaleMu L) f → ⟪Band.e (density φ),x⟫ = 1 →
      Band.Mode (density φ) (α-1) f 0 (scaleMu L) x y →
      ∀ {a c₀ : ℝ} {lam B : ℝ → ℝ}, c₀ ∈ Ioc (0:ℝ) 1 →
      ∀ (v : TimeChange.Evolution a (scaleQ L) (duration c₀ f L) f E lam B),
      let S := clockSchedule v (scaleQ_pos L)
      let T := duration c₀ f L
      let Q := scaleQ L
      let ρ := radius (f*scaleMu L) ((L^78)⁻¹)
      ∀ {g : FullGraph (density φ)} {X : ℝ → FullGraph (density φ)} {F : ℝ → ℝ → ℂ},
      0 < ‖g‖ → ‖g‖ ≤ Real.sqrt 2 →
      S.GraphPrincipal σ w.bump.profile zero_le_one (principalProjection x y)
        (modeTerminal x y) g ((L^78)⁻¹) X →
      w.ClassicalGraph S 1 X F →
      WaveBounds a (-2*T) (-T) Q (Q^(30*⌈E⌉₊+200)) ρ g X →
      (∀ r ∈ Icc a 0, X r ≠ 0) ∧
      ∀ m, Band.JetBound ε (F a) m (Q^(d m) * ((L^78)⁻¹ * Real.exp (-2*c₀*L))) := by
  obtain ⟨d,hd⟩ := principal_uniform_trace w σ E
  refine ⟨fun m => d m + ((30*⌈E⌉₊+200)+1),?_⟩
  filter_upwards [hd,eventually_ge_atTop 1,scaleQ_tendsto.eventually_ge_atTop 4] with L h hL hQ
  intro f x y hf hx hm a c₀ lam B hc v S T Q ρ g X F hg hg' hX hF hB
  have hf₀ := hf.pos σ w.bump.profile
  have hT : 0 < T := (scale_duration hf₀ hL hc).1
  have ha : a ≤ -2*T := v.start.le
  have ha' : a ≤ 0 := by linarith only [ha,hT]
  have hL₀ := zero_lt_one.trans_le hL
  have hq : 0 < Q := scaleQ_pos L
  have hr : 0 < ρ (-2*T) := radius_pos (by positivity) _ _
  refine ⟨principal_ne_zero w σ S ha' (norm_pos_iff.mp hg) (by positivity) hX hF,?_⟩
  intro m
  obtain ⟨z,hz,hz'⟩ := h m hf hx hm hc v hX
  have hq' : 2*‖g‖ ≤ Q := by
    have hs : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
    linarith only [hg',hs,hQ]
  have hi := hB.initial_window a (left_mem_Icc.mpr ha)
  rw [mul_comm 2,mul_assoc _ 2] at hi
  have he := hi.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hq' (pow_nonneg hq.le _)) hr.le)
  have hh := hz'.trans (mul_le_mul_of_nonneg_left he (pow_nonneg hq.le _))
  refine ⟨z,?_,fun _ _ => congrFun
    (StripProfile.ClassicalGraph.identify w S hF (left_mem_Icc.mpr ha') hz) _⟩
  rw [← double_radius hf₀ hL₀ c₀,pow_add Q (d m),pow_succ Q (30*⌈E⌉₊+200),
    mul_assoc (Q^(d m))]
  exact hh

end GsqgSingular.WeightedStep
