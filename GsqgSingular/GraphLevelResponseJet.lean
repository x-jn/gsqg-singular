/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseDriven

@[expose] public section

/-!
# Commuting the time equation with the spatial derivatives

A time equation for the zeroth vertical coordinate implies the same
equation in the full common jet space. This uses uniqueness of the
vertical derivatives on the closed domain. It gives time differentiation
of both the horizontal and the vertical Fourier multipliers.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.GraphLevel.ErrorMode.Time
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Horizontal.KernelData (Strip)

variable {S ε l : ℝ} {m n j a : ℕ} {μ : Measure ℝ} {W : Weights (J S)}
    {h : 0 ≤ S}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 850000

theorem Derivative.jet {f g : Curves S ε m} (hd : Derivative h f g)
    (he : 0 < ε) (he' : ε ≤ 1/10) (t : J S) :
    HasDerivWithinAt (fun r => f (projIcc 0 S h r)) (g t) (J S) t := by
  let G := fun r => g (projIcc 0 S h r)
  have hc : Continuous G := g.continuous.comp continuous_projIcc
  have H := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t.val)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have ht : G t = g t := by rw [show G t = g (projIcc 0 S h t) from rfl,projIcc_of_mem h t.property]
  rw [ht] at H
  refine (H.add_const (f (projIcc 0 S h 0))).hasDerivWithinAt.congr_of_mem
    (fun r hr => ?_) t.property
  apply sub_eq_iff_eq_add.mp
  obtain ⟨hp,hu⟩ := domain_geometry he he'
  apply coord_zero_injective _ _ hp hu
  apply ContinuousMap.ext
  intro y
  let L := coordCLM (domain ε) m 0 y
  change L (f (projIcc 0 S h r) - f (projIcc 0 S h 0)) = L (∫ s in (0:ℝ)..r, G s)
  rw [map_sub,← L.intervalIntegral_comp_comm (hc.intervalIntegrable 0 r)]
  have hi := (derivative_iff h f g).mp hd ⟨r,hr⟩ y
  rw [change_eq] at hi
  exact hi

/-- At constant scale the spatial operators commute with time differentiation. -/
theorem Follows.diff {u v : Strip W μ ε m} (hd : Follows h u v)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hω : ∀ t, W.ω t = l) (hn : j+n+a ≤ m) :
    Follows h ((W.diff (domain ε) hn).map μ u) ((W.diff (domain ε) hn).map μ v) := by
  filter_upwards [hd,diff_coeff hn u,diff_coeff hn v] with k hk hu hv
  intro t y
  let L : Jet (domain ε) m →L[ℂ] ℂ := (coordCLM (domain ε) n 0 y).comp
    ((↑(k*l)*Complex.I)^a • derivativeCLM (domain ε) m (by omega : j+n ≤ m))
  have d := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt _ (hk.jet he he' t)
  rw [read_mem, hv, hω]
  unfold read
  simp only [hu,hω]
  exact d

def verticalX (hn : n+1 ≤ m) (u : Strip W μ ε m) : Strip W μ ε n :=
  (W.diff (domain ε) (by omega : 1+n+0 ≤ m)).map μ u

theorem verticalX_column (h : 0 ≤ S) (hn : n+1 ≤ m) (u : Strip W μ ε m) :
    column h (verticalX hn u) 0 = column h u 1 := by
  let D := derivativeCLM (domain ε) m (by omega : 1+n ≤ m)
  funext p
  let t := projIcc 0 S h p.1.1
  have he : atTime (verticalX hn u) t =ᵐ[μ] fun k => D (atTime u t k) := by
    filter_upwards [diff_coeff (by omega : 1+n+0 ≤ m) u] with k hk
    simpa only [pow_zero,one_smul] using! hk t
  have h₁ := synth_congr he p.1.2
  rw [synth_map D ((KernelData.atTime_data u t).integrable (W.ω_pos t).le),synth_atTime,synth_atTime] at h₁
  change (value 0 (synth μ (coeff (verticalX hn u)) p.1.2 t) p.2).re = _
  rw [h₁]
  simp only [column,value,component_eq _ _ (Nat.zero_le n),component_eq _ _ (by omega : 1 ≤ m)]
  rfl

end GsqgSingular.GraphLevel.ErrorMode.Time
