/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyKernelFrechet
public import GsqgSingular.EarlyKernelSpatial
public import GsqgSingular.GraphLevelIBP

@[expose] public section

/-!
# Identification with the compact Green potential of the graph equation

The early scalar is not required to be the height parametrization of
a graph. Only C¹ regularity is used. In particular all principal values
are taken with the same sign, normalization and disk truncations as in
(nl:level).
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff Topology

namespace GsqgSingular.EarlyKernel
open PV PV.Convolution GraphLevel
open GlobalEnergy (axis)

variable {α d : ℝ} {f : Field}

/-- The product cutoff of (nl:level) with the taper of the local velocity. -/
def Gd (α d : ℝ) := GraphKernel.cutoff taper d α (GraphKernel.greenConstant α)

theorem uncurry_Gd (ha : 1 < α) (hb : α < 2) (d : ℝ) :
    Function.uncurry (Gd α d) = outer d * green α := by
  funext z
  rw [Pi.mul_apply, Principal.green_eq_potential ha hb]
  change taper (z.1/d) * taper (z.2/d) * _ =
    taper (d⁻¹ * z.1) * taper (d⁻¹ * z.2) * _
  rw [div_eq_inv_mul, div_eq_inv_mul]

theorem Gd_integrable (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hf : Continuous f)
    (x : Point) : Integrable (fun z : Point => Gd α d z.1 z.2 * f (x-z)) := by
  change Integrable (fun z => Function.uncurry (Gd α d) z * f (x-z))
  rw [uncurry_Gd ha hb]
  exact masked_integrable hb hd (fun _ => rfl) (hf.comp (continuous_const.sub continuous_id))

theorem potential_C1 (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (potential (Gd α d) f) ∧ ∀ x : Point,
      Integrable (derivativeIntegrand (Gd α d) f x) ∧
      HasFDerivAt (potential (Gd α d) f) (∫ z, derivativeIntegrand (Gd α d) f x z) x := by
  let D := derivativeIntegrand (Gd α d) f
  let K : Field := fun z => Gd α d z.1 z.2
  have hi : Integrable K := by
    have h := Gd_integrable ha hb hd (continuous_const (y := (1:ℝ))) 0
    simpa only [K, mul_one] using h
  have hc := hf.continuous_fderiv one_ne_zero
  have hm (x : Point) : AEStronglyMeasurable (D x) volume :=
    hi.aestronglyMeasurable.smul (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hbnd (x : Point) : ∃ A : ℝ, 0 ≤ A ∧
      ∀ z, ∀ y ∈ Metric.ball x 1, ‖D y z‖ ≤ ‖K z‖ * A := by
    obtain ⟨B,hB⟩ := (isCompact_closedBall x (1+d)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨|B|,abs_nonneg _,fun z y hy => ?_⟩
    change ‖K z • fderiv ℝ f (y-z)‖ ≤ _
    by_cases hz : d ≤ ‖z‖
    · have h : K z = 0 := by
        change Function.uncurry (Gd α d) z = 0
        rw [uncurry_Gd ha hb d, Pi.mul_apply, outer_zero hd hz, zero_mul]
      simp [h]
    have hs := LocalKernel.shift_mem (x := y) (le_of_not_ge hz)
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (hB (y-z) ?_).trans (le_abs_self _)
    rw [Metric.mem_closedBall] at hs ⊢
    linarith [dist_triangle (y-z) y x, Metric.mem_ball.mp hy]
  have hD (x : Point) : Integrable (D x) ∧
      HasFDerivAt (potential (Gd α d) f) (∫ z, D x z) x := by
    obtain ⟨A,_,hA⟩ := hbnd x
    have hI := hi.norm.mul_const A
    refine ⟨hI.mono' (hm x) (Eventually.of_forall fun z => hA z x
      (Metric.mem_ball_self zero_lt_one)), ?_⟩
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y z => K z * f (y-z)) (F' := D) (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun y => (Gd_integrable ha hb hd hf.continuous y).aestronglyMeasurable)
      (Gd_integrable ha hb hd hf.continuous x) (hm x) (Eventually.of_forall hA) hI ?_
    filter_upwards with z y _
    have h : HasFDerivAt (fun w => f (w-z)) (fderiv ℝ f (y-z)) y := by
      simpa using! (hf.differentiable one_ne_zero (y-z)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub (hasFDerivAt_const z y))
    exact h.const_smul (K z)
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨_,?_,fun x => (hD x).2⟩,hD⟩
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨A,_,hA⟩ := hbnd x
  refine continuousAt_of_dominated (F := D) (Eventually.of_forall hm) ?_
    (hi.norm.mul_const A) ?_
  · filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    exact Eventually.of_forall fun z => hA z y hy
  · filter_upwards with z
    exact ((continuous_const (y := K z)).smul
      (hc.comp (continuous_id.sub (continuous_const (y := z))))).continuousAt

theorem Kd_eq_velocity (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hf : ContDiff ℝ 1 f) :
    Kd α d f = velocity (Gd α d) f := by
  funext x
  obtain ⟨hi,he⟩ := (potential_C1 ha hb hd hf).2 x
  have h (i : Bool) : component i (Kd α d f x) = component i (velocity (Gd α d) f x) := by
    have hs (D : Point →L[ℝ] ℝ) :
        component i (GraphLevel.hamiltonian D) = (if i then 1 else -1) * D (axis (!i)) := by
      cases i <;> simp [axis,component,GraphLevel.hamiltonian]
    rw [Kd_component, kdComp, outer,
      square_integral ha hb zero_lt_one hd (O := .id ℝ Point) (fun _ => rfl) hf,
      Real.one_rpow, mul_one, velocity, hs, he.fderiv, ContinuousLinearMap.integral_apply hi]
    rw [← show Function.uncurry (Gd α d) = mask d (.id ℝ Point) * green α
      from uncurry_Gd ha hb d]
    rfl
  exact Prod.ext (h false) (h true)

theorem Gd_principal (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hf : ContDiff ℝ 1 f) (x : Point) : IsPrincipalValue (Gd α d) f x := by
  intro i g
  have hk := kd_local ha hb hd i
  have hg (r : ℝ) (hr : 0 < r) :
      g =ᵐ[volume.restrict (exterior r)] fun z => kdComp α d i z * f (x-z) := by
    filter_upwards [ae_restrict_mem (exterior_measurable r)] with z hz
    have h : z ≠ 0 := by
      intro he
      have hh : r < radius z := hz
      simp [he,radius,sqLen] at hh
      linarith
    unfold g
    rw [uncurry_Gd ha hb, kdComp_eq_gradient ha d i h]
  constructor
  · intro r hr
    have h₁ : IntegrableOn (fun z => kdComp α d i z * (f (x-z)-f x)) (exterior r) :=
      (hk.integrable hf x).integrableOn
    have h₂ := (kernel_integrableOn zero_lt_one hk.bound hr).mul_const (f x)
    refine Integrable.congr ?_ (hg r hr).symm
    exact (h₁.add h₂).congr (Eventually.of_forall fun z => by
      simp only [Pi.add_apply, mul_sub, sub_add_cancel])
  · rw [← Kd_eq_velocity ha hb hd hf]
    refine (Kd_principal ha hb hd hf i x).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact integral_congr_ae (hg r hr).symm

/-- The difference estimate with the original velocity in (nl:level). -/
theorem graph_error {n : ℕ} {A ε : ℝ} {x : Point}
    (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hε : 0 < ε)
    (hf : ContDiff ℝ (n+1 : ℕ) f) (hA : 0 ≤ A)
    (hD : ∀ y ∈ Metric.closedBall x ε, ‖iteratedFDeriv ℝ (n+1) f y‖ ≤ A) :
    ‖iteratedFDeriv ℝ n (velocity (Gd α d) f - EarlyProfile.conv (kc α d ε) f) x‖ ≤
      4 * cost α * ε ^ (2-α) * A := by
  rw [← Kd_eq_velocity ha hb hd (hf.of_le (by simp))]
  exact error_frechet ha hb hd hε hf hA hD

theorem graph_spatial {S : ℝ} {n : ℕ} {W : Path}
    (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hw : EarlyProfile.Spatial S (n+1) W) :
    EarlyProfile.Spatial S n (fun t => velocity (Gd α d) (W t)) := by
  have h : (fun t : Icc (0:ℝ) S => velocity (Gd α d) (W t)) =
      fun t : Icc (0:ℝ) S => Kd α d (W t) := by
    funext t
    exact (Kd_eq_velocity ha hb hd ((hw.1 t t.property).of_le (by simp))).symm
  refine EarlyProfile.spatial_iff.mpr ?_
  rw [h]
  exact EarlyProfile.spatial_iff.mp (Kd_spatial ha hb hd hw)

end GsqgSingular.EarlyKernel
