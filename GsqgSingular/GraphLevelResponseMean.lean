/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseDriven

@[expose] public section

/-!
# Conservation of the horizontal mean of the graph

This also applies when the potential that drives the graph has nonzero
mean or the frequency measure has both continuous and discrete parts.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.GraphLevel.ErrorMode.Time
open Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)

variable {S ε : ℝ} {m n : ℕ} {μ : Measure ℝ} {W : Weights (J S)}
    {h : 0 ≤ S} {hn : n+1 ≤ m} {u g : Strip W μ ε m}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

theorem Follows.zero_constant (hf : Follows h u (scaledX hn g))
    (he : 0 < ε) (he' : ε ≤ 1/10) :
    ∀ᵐ k ∂μ, k = 0 → ∀ t : J S, coeff u k t = coeff u k ⟨0,left_mem_Icc.mpr h⟩ := by
  filter_upwards [hf,diff_coeff (by omega : 0+n+1 ≤ m) g] with k hd hm
  intro hk t
  have h₀ : coeff (scaledX hn g) k = 0 := by
    apply ContinuousMap.ext
    intro r
    simpa only [hk,zero_mul,Complex.ofReal_zero,pow_one,zero_smul] using! hm r
  rw [h₀,derivative_iff] at hd
  obtain ⟨hp,hu⟩ := domain_geometry he he'
  apply coord_zero_injective _ _ hp hu
  apply ContinuousMap.ext
  intro y
  have hy := hd t y
  rw [change_eq,map_zero,read_mem,read,projIcc_of_mem h (left_mem_Icc.mpr h)] at hy
  exact sub_eq_zero.mp hy

theorem Follows.project_eq_of_initial (hf : Follows h u (scaledX hn g))
    (he : 0 < ε) (he' : ε ≤ 1/10)
    (hi : ∀ᵐ k ∂μ, k = 0 → coeff u k ⟨0,left_mem_Icc.mpr h⟩ = 0) :
    project u = u := by
  apply eq_of_coeff_ae
  filter_upwards [project_coeff u,hf.zero_constant he he',hi] with k hp hz h₀
  rw [hp]
  by_cases hk : k = 0
  · have hu : coeff u k = 0 := ContinuousMap.ext fun t => (hz hk t).trans (h₀ hk)
    rw [hu,hk,Mixed.nonzero_zero]
  · exact Mixed.nonzero_apply _ hk

end GsqgSingular.GraphLevel.ErrorMode.Time

namespace GsqgSingular.GraphLevel.ErrorMode
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Horizontal.KernelData (Strip)

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {W : Weights T} {μ : Measure ℝ} {m : ℕ} {ε S : ℝ}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 850000

/-- Removing the zero atom in the output subtracts its actual value
from the whole synthesized jet. This is valid for all horizontal points. -/
theorem synth_constant (hμ : μ {0} = 1) (u : Strip W μ ε m) (x : ℝ) :
    synth μ (coeff (u - project u)) x = coeff u 0 := by
  unfold synth
  refine Eq.trans ?_ (Mixed.integral_spike hμ (coeff u 0))
  apply integral_congr_ae
  filter_upwards [coeff_sub u (project u),project_coeff u] with k hs hp
  rw [hs,Pi.sub_apply,hp]
  by_cases hk : k = 0
  · simp [hk]
  · rw [Mixed.nonzero_apply _ hk,sub_self,smul_zero,Mixed.spike_ne _ hk]

theorem projected_value (hμ : μ {0} = 1) (u : Strip W μ ε m) (t : T)
    (x : ℝ) (y : domain ε) :
    coord (domain ε) m 0 (synth μ (coeff (project u)) x t) y =
      coord (domain ε) m 0 (synth μ (coeff u) x t) y -
        coord (domain ε) m 0 (coeff u 0 t) y := by
  let L := (coordCLM (domain ε) m 0 y).comp (W.synthCLM μ (domain ε) m t x)
  have hc : L (u - project u) = coord (domain ε) m 0 (coeff u 0 t) y :=
    congrArg (fun f : C(T, Jet (domain ε) m) => coord (domain ε) m 0 (f t) y)
      (synth_constant hμ u x)
  rw [map_sub] at hc
  rw [← hc]
  change L (project u) = L u - (L u - L (project u))
  abel

theorem Realizes.projected_physical [FirstCountableTopology T]
    {α L δ C : ℝ} {p : ℝ → ℝ} {F : Strip W μ ε m → Strip W μ ε m}
    (h : Realizes α L δ p C F) (hμ : μ {0} = 1)
    {u v : Strip W μ ε m} (hu : ‖u‖ ≤ 1/32) (hv : ‖v‖ ≤ 1/32)
    (t : T) {f g : Field} (hf : Measurable f) (hg : Measurable g)
    (hᵤ : GraphKernel.Represents μ (atTime u t) f)
    (hᵥ : GraphKernel.Represents μ (atTime v t) g)
    (x : Point) (hx : x.2 ∈ domain ε) :
    coord (domain ε) m 0 (synth μ (coeff (project (F u - F v))) x.1 t) ⟨x.2,hx⟩ =
      ((errorPotential α L δ (W.ω t) p f x - errorPotential α L δ (W.ω t) p g x : ℝ) : ℂ) -
        coord (domain ε) m 0 (coeff (F u - F v) 0 t) ⟨x.2,hx⟩ := by
  rw [projected_value hμ,h.physical u v hu hv t f g hf hg hᵤ hᵥ x hx]

namespace Time

variable {V : Weights (J S)} {h : 0 ≤ S} {Ψ : Path} {u g : Strip V μ ε m}

theorem column_project (hμ : μ {0} = 1) (h : 0 ≤ S) (g : Strip V μ ε m)
    (t : J S) (x : ℝ) (y : domain ε) :
    column h (project g) 0 ((t,x),y) = column h g 0 ((t,x),y) -
      (coord (domain ε) m 0 (coeff g 0 t) y).re := by
  rw [column_eq,column_eq,projected_value hμ,Complex.sub_re]

/-- The exterior trace is unchanged as a condition on the graph if
one drops the zero output only after its full evaluation. -/
theorem trace_project_iff (hμ : μ {0} = 1) : Trace h u (project g) Ψ ↔ Trace h u g Ψ := by
  constructor
  · intro hd t y
    obtain ⟨c,hc⟩ := hd t y
    refine ⟨c - (coord (domain ε) m 0 (coeff g 0 t) y).re,fun x => ?_⟩
    rw [hc,column_project hμ]
    ring
  · intro hd t y
    obtain ⟨c,hc⟩ := hd t y
    refine ⟨c + (coord (domain ε) m 0 (coeff g 0 t) y).re,fun x => ?_⟩
    rw [hc,column_project hμ]
    ring

end Time
end GsqgSingular.GraphLevel.ErrorMode
