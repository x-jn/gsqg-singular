/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PeriodicYoungContour
public import GsqgSingular.PeriodicYoungHolomorphic

@[expose] public section

/-!
# The holomorphic extension of the horizontal coefficient

The vertical variable has a fixed complex neighborhood in strip
coordinates. The integration and the Fourier basis here are in physical
coordinates, with length normalization 1/(2π).
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology
namespace GsqgSingular.PeriodicYoung

variable {α δ s y x : ℝ} {Y : ℂ}

theorem trace_integrable (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (n : ℤ) (hs : |s| ≤ δ/8) (hy : Y ∈ domain) :
    IntegrableOn (fun x : ℝ => traceMode α δ n s Y x) (Icc (-π) π) :=
  ((trace_holomorphic ha hb hδ hd n hs hy).continuousOn.comp
    Complex.continuous_ofReal.continuousOn
    (fun _ hx => strip_real hδ (abs_le.mpr hx))).integrableOn_compact isCompact_Icc

theorem trace_bound (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (n : ℤ) (hs : |s| ≤ δ/8) (hy : Y ∈ domain) (hx : |x| ≤ π) :
    ‖traceMode α δ n s Y x‖ ≤ Riesz.complexConstant α * δ^(-α) := by
  rw [traceMode,norm_mul,osc_real,Riesz.wave_norm,one_mul]
  exact Riesz.complexGreen_bound ha hb hδ hd (separated hδ hd hs (strip_real hδ hx) hy)

theorem lineKernel_continuous (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (n : ℤ) (hy : Y ∈ domain) :
    ContinuousOn (fun s => lineKernel α δ n s Y) (Icc (-(δ/8)) (δ/8)) := by
  refine (continuousOn_const (c:=((2*π)⁻¹:ℝ))).smul (continuousOn_of_dominated
    (F:=fun s (x : ℝ) => traceMode α δ n s Y x)
    (μ:=volume.restrict (Icc (-π) π)) (s:=Icc (-(δ/8)) (δ/8)) (bound:=fun _ => Riesz.complexConstant α * δ^(-α))
    (fun s hs => (trace_integrable ha hb hδ hd n (abs_le.mpr hs) hy).aestronglyMeasurable)
    ?_ (integrable_const _) ?_)
  · intro s hs
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact trace_bound ha hb hδ hd n (abs_le.mpr hs) hy (abs_le.mpr hx)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    refine continuousOn_const.mul (Riesz.complexGreen_continuousOn ha hb hδ
      (x:=fun _ => (x:ℂ)) (y:=fun s : ℝ => δ*Y-s) continuousOn_const (by fun_prop) ?_)
    exact fun _ hs => separated hδ hd (abs_le.mpr hs) (strip_real hδ (abs_le.mpr hx)) hy

theorem lineKernel_holomorphic (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (n : ℤ) (hs : |s| ≤ δ/8) : DifferentiableOn ℂ (lineKernel α δ n s) domain := by
  have h : DifferentiableOn ℂ
      (fun Y => ∫ x : ℝ in Icc (-π) π, traceMode α δ n s Y x) domain := by
    refine holomorphic_integral domain_open (F:=fun Y (x : ℝ) => traceMode α δ n s Y x)
      (b:=fun _ => Riesz.complexConstant α * δ^(-α))
      (fun _ hy => trace_integrable ha hb hδ hd n hs hy) (integrable_const _) ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      refine (differentiableOn_const (osc n x)).mul (Riesz.complexGreen_holomorphic ha hb hδ domain_open
        (x:=fun _ => (x:ℂ)) (y:=fun Y : ℂ => δ*Y-s) (differentiableOn_const _) (by fun_prop) ?_)
      exact fun _ hy => separated hδ hd hs (strip_real hδ (abs_le.mpr hx)) hy
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx Y hy
      exact trace_bound ha hb hδ hd n hs hy (abs_le.mpr hx)
  unfold lineKernel
  simpa only [Complex.real_smul] using! h.const_mul (((2*π)⁻¹:ℝ):ℂ)

theorem lineKernel_real (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (n : ℤ) (hs : |s| ≤ δ/8) (_hy : 1/2 ≤ |y|) (hy' : |y| ≤ 3/2) :
    lineKernel α δ n s y = (2*π)⁻¹ • ∫ x : ℝ in Icc (-π) π,
      Riesz.wave n x * (Riesz.periodicGreen α (x,δ*y-s):ℂ) := by
  have hv : |δ*y-s| ≤ π := by
    have h := abs_sub (δ*y) s
    rw [abs_mul,abs_of_pos hδ] at h
    linarith [mul_le_mul_of_nonneg_left hy' hδ.le,two_le_pi]
  unfold lineKernel
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  rw [traceMode,osc_real,← Complex.ofReal_mul,← Complex.ofReal_sub,
    Riesz.complexGreen_real ha hb (abs_le.mpr hx) hv]

end GsqgSingular.PeriodicYoung
