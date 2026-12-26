/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowReverse
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

/-!
# Variational solutions for integrable matrix fields

The field can be discontinuous. An exponential of the integral of the
operator norm makes the Volterra map a contraction on the full interval.
This weight is internal to the existence proof. It is absent from all
propagator bounds.
-/

noncomputable section
namespace GsqgSingular.OldFlow

open Set Real MeasureTheory Filter MovingFrame

variable {a b : ℝ} {A : ℝ → Mat}

namespace IntegralPath

def rho (A : ℝ → Mat) (a t : ℝ) := Real.exp (2 * ∫ r in a..t, ‖A r‖)

theorem positive (A : ℝ → Mat) (a t : ℝ) : 0 < rho A a t := exp_pos _

theorem rho_ac (hA : IntervalIntegrable A volume a b) :
    AbsolutelyContinuousOnInterval (rho A a) a b := by
  have h := hA.norm.absolutelyContinuousOnInterval_intervalIntegral
    (left_mem_uIcc (a := a) (b := b))
  exact ac_smooth (f := Real.exp) (h.const_mul 2) (fun _ _ => Real.contDiff_exp.contDiffAt)

theorem primitive_bound (hA : IntervalIntegrable A volume a b) :
    (∫ r in a..b, ‖A r‖ * rho A a r) ≤ rho A a b / 2 := by
  have hi : (∫ r in a..b, 2*(‖A r‖*rho A a r)) =
      ∫ r in a..b, deriv (rho A a) r := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hA.norm.ae_hasDerivAt_integral] with r h hr
    have hd : HasDerivAt (rho A a) (2*(‖A r‖*rho A a r)) r := by
      apply (((h (uIoc_subset_uIcc hr) a left_mem_uIcc).const_mul 2).exp).congr_deriv
      unfold rho
      ring
    exact hd.deriv.symm
  rw [intervalIntegral.integral_const_mul,(rho_ac hA).integral_deriv_eq_sub] at hi
  linarith only [hi,positive A a a]

theorem action_integrable (hA : IntervalIntegrable A volume a b)
    {w : ℝ → Point} (hw : ContinuousOn w (uIcc a b)) :
    IntervalIntegrable (fun t => A t (w t)) volume a b := by
  obtain ⟨K,hk⟩ := isCompact_uIcc.exists_bound_of_continuousOn hw
  have h := hA.norm.mul_const K
  have he : Continuous (fun z : Mat × Point => z.1 z.2) := continuous_fst.clm_apply continuous_snd
  rw [intervalIntegrable_iff] at h hA ⊢
  refine Integrable.mono' h (he.comp_aestronglyMeasurable (hA.aestronglyMeasurable.prodMk
    ((hw.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_Ioc))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact ((A t).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hk _ (uIoc_subset_uIcc ht)) (norm_nonneg _))

abbrev Curves (a b : ℝ) := C(Icc a b, Point)

def source (hab : a ≤ b) (A : ℝ → Mat) (w : Curves a b) (r : ℝ) : Point :=
  A r (rho A a r • w (projIcc a b hab r))

theorem source_integrable (hab : a ≤ b) (hA : IntervalIntegrable A volume a b) (w : Curves a b) :
    IntervalIntegrable (source hab A w) volume a b :=
  action_integrable hA ((rho_ac hA).continuousOn.smul
    (w.continuous.comp continuous_projIcc).continuousOn)

def update (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (x : Point) (w : Curves a b) : Curves a b :=
  ⟨fun t => (rho A a t)⁻¹ • (x + ∫ r in a..t.val, source hab A w r),
    (((rho_ac hA).continuousOn.mono Icc_subset_uIcc).domRestrict.inv₀
      (fun _ => (positive _ _ _).ne')).smul
        (((Propagator.primitive_ac (source_integrable hab hA w) left_mem_uIcc x).continuousOn.mono
          Icc_subset_uIcc).domRestrict)⟩

theorem difference (hab : a ≤ b) (A : ℝ → Mat) (u v : Curves a b) (t : ℝ) :
    ‖source hab A u t - source hab A v t‖ ≤ ‖A t‖*rho A a t * ‖u-v‖ := by
  unfold source
  rw [← map_sub,← smul_sub]
  refine ((A t).le_opNorm _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (positive _ _ _),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((u-v).norm_coe_le_norm _) (positive _ _ _).le) (norm_nonneg _)

theorem contract (hab : a ≤ b) (hA : IntervalIntegrable A volume a b) (x : Point) :
    ContractingWith (1/2) (update hab hA x) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul (fun u v => ?_)⟩
  rw [dist_eq_norm,dist_eq_norm]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
  intro t
  have hsub := uIcc_subset_uIcc_left (Icc_subset_uIcc t.property)
  have hu := (source_integrable hab hA u).mono_set hsub
  have hv := (source_integrable hab hA v).mono_set hsub
  have ha := hA.mono_set hsub
  have hi := (ha.norm.mul_continuousOn (rho_ac ha).continuousOn).mul_const ‖u-v‖
  have he := (intervalIntegral.norm_integral_le_integral_norm t.property.1
    (f := fun r => source hab A u r - source hab A v r)).trans
    (intervalIntegral.integral_mono_on t.property.1 (hu.sub hv).norm hi
      (fun r _ => difference hab A u v r))
  change ‖(rho A a t)⁻¹ • (x+∫ r in a..t.val, source hab A u r) -
    (rho A a t)⁻¹ • (x+∫ r in a..t.val, source hab A v r)‖ ≤ _
  rw [← smul_sub,add_sub_add_left_eq_sub,← intervalIntegral.integral_sub hu hv,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (positive _ _ _)),inv_mul_le_iff₀ (positive _ _ _)]
  rw [intervalIntegral.integral_mul_const] at he
  refine he.trans ?_
  push_cast
  linarith only [mul_le_mul_of_nonneg_right (primitive_bound ha) (norm_nonneg (u-v))]

end IntegralPath

theorem linear_exists (hab : a ≤ b) (hA : IntervalIntegrable A volume a b) (x : Point) :
    ∃ w, LinearPath A a b w ∧ w a = x := by
  let u := ContractingWith.fixedPoint (IntegralPath.update hab hA x)
    (IntegralPath.contract hab hA x)
  have hu : IntegralPath.update hab hA x u = u :=
    (IntegralPath.contract hab hA x).fixedPoint_isFixedPt
  let f := IntegralPath.source hab A u
  let w t := x + ∫ r in a..t, f r
  have hw (t : ℝ) (ht : t ∈ Icc a b) : f t = A t (w t) := by
    have h : (IntegralPath.rho A a t)⁻¹ • w t = u ⟨t,ht⟩ :=
      congrArg (fun v : IntegralPath.Curves a b => v ⟨t,ht⟩) hu
    change A t (IntegralPath.rho A a t • u (projIcc a b hab t)) = _
    rw [projIcc_of_mem hab ht,
      ← h,smul_inv_smul₀ (IntegralPath.positive _ _ _).ne']
  have hi : IntervalIntegrable f volume a b := IntegralPath.source_integrable hab hA u
  refine ⟨w,⟨Propagator.primitive_ac hi left_mem_uIcc x,?_⟩,by simp [w]⟩
  filter_upwards [hi.ae_hasDerivAt_integral] with r h hr
  exact ((h (Icc_subset_uIcc hr) a left_mem_uIcc).const_add x).congr_deriv (hw _ hr)

end GsqgSingular.OldFlow
end
