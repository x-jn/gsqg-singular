/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszVertical
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

@[expose] public section

/-!
# Heat-time formulas for the normalized plane and frozen kernels

This module also imports the normalization, both Fourier identities and
their absolute convergence statements.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology
namespace GsqgSingular.Riesz

variable {α u v q : ℝ}

/-- Heat representation of the Green function away from the origin. -/
theorem plane_heat (ha : 1 < α) {x : ℝ} (h : (x,v) ≠ (0,0)) :
    IntegrableOn (reciprocal (α/2) (x^2+v^2)) (Ioi 0) ∧
    G α x v = (4*π*Gamma (1-α/2))⁻¹ *
      ∫ t in Ioi (0:ℝ), t ^ (-(α/2)-1) * exp (-((x^2+v^2)/(4*t))) := by
  have hA : 0 < x^2+v^2 := by
    rw [← GraphKernel.radius_sq]
    exact sq_pos_of_pos (GraphKernel.radius_pos h)
  have hs := half_pos (zero_lt_one.trans ha)
  refine ⟨reciprocal_integrable hs hA,?_⟩
  change G α x v = _ * ∫ t in Ioi 0, reciprocal (α/2) (x^2+v^2) t
  have hpow : (4:ℝ)^(α/2) = (2:ℝ)^α := by
    rw [show (4:ℝ)=(2:ℝ)^(2:ℝ) by rw [rpow_two]; norm_num,
      ← rpow_mul (by norm_num : (0:ℝ) ≤ 2),show (2:ℝ)*(α/2) = α by ring]
  rw [G_eq,reciprocal_mellin hs hA,div_rpow hA.le (by norm_num),
    rpow_neg (by norm_num : (0:ℝ) ≤ 4),div_inv_eq_mul,hpow,
    rpow_sub (by norm_num : (0:ℝ) < 2),rpow_two,neg_div]
  ring

/-- Frozen heat kernel in forward heat time, with q = α - 1. -/
def bandTime (q k v t : ℝ) : ℝ :=
  t ^ (-(q/2)-1) * exp (-(k^2*t) - v^2/(4*t))

private theorem bandTime_subst (q k v : ℝ) (hu : 0 < u) :
    (|(-1:ℝ)| * u ^ ((-1:ℝ)-1)) • bandTime q k v (u ^ (-1:ℝ)) =
      4^(q/2-1) * (Band.heat q |v| (1/4*u) * Band.damp |k| (1/4*u)) := by
  have hp : (4:ℝ)^(q/2-1) * (1/4*u)^(q/2-1) = u^(q/2-1) := by
    rw [← mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity),show (4:ℝ)*(1/4*u)=u by ring]
  rw [bandTime,smul_eq_mul,abs_neg,abs_one,one_mul,← rpow_mul hu.le,← mul_assoc,
    ← rpow_add hu,show (-1:ℝ) - 1 + -1 * (-(q/2)-1) = q/2-1 by ring,rpow_neg_one,
    Band.heat,Band.damp,sq_abs,sq_abs,
    show -(k^2 * u⁻¹) - v^2/(4*u⁻¹) =
      -(v^2*(1/4*u)) + -(k^2/(4*(1/4*u))) by field_simp; ring, exp_add]
  rw [← hp]
  ring

theorem bandTime_integrable (hq : q ∈ Ioo (0:ℝ) 1) (k : ℝ) (hv : v ≠ 0) :
    IntegrableOn (bandTime q k v) (Ioi 0) := by
  let H := fun u => Band.heat q |v| u * Band.damp |k| u
  have hi : IntegrableOn (fun u => H (1/4*u)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff H 0 (by norm_num : (0:ℝ) < 1/4),mul_zero]
    exact Band.G_density_integrable hq _ (abs_pos.mpr hv)
  apply (integrableOn_Ioi_comp_rpow_iff _ (p:=-1) (by norm_num)).mp
  exact (hi.const_mul ((4:ℝ)^(q/2-1))).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hu => (bandTime_subst q k v hu).symm)

/-- Frozen heat-time formula with the prefactor in the forward variable. -/
theorem band_heat (hq : q ∈ Ioo (0:ℝ) 1) (k : ℝ) (hv : v ≠ 0) :
    Band.G q |k| |v| = (2*√π*Gamma ((1-q)/2))⁻¹ * ∫ t in Ioi 0, bandTime q k v t := by
  let H := fun u => Band.heat q |v| u * Band.damp |k| u
  have h : (∫ t in Ioi 0, bandTime q k v t) =
      (4:ℝ)^(q/2-1) * (4 * ∫ u in Ioi 0, H u) := by
    rw [← integral_comp_rpow_Ioi _ (p:=-1) (by norm_num)]
    have hi := integral_comp_mul_left_Ioi H 0 (by norm_num : (0:ℝ) < 1/4)
    rw [mul_zero,smul_eq_mul,show (1/4:ℝ)⁻¹ = 4 by norm_num] at hi
    rw [← hi,← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hu => bandTime_subst q k v hu
  have hp : (4:ℝ)^(q/2-1) = (2:ℝ)^q / 4 := by
    rw [rpow_sub_one (by norm_num : (4:ℝ) ≠ 0),
      show (4:ℝ)=(2:ℝ)^(2:ℝ) by rw [rpow_two]; norm_num,
      ← rpow_mul (by norm_num : (0:ℝ) ≤ 2),show (2:ℝ)*(q/2)=q by ring]
  rw [h,hp,Band.G_integral hq _ (abs_pos.mpr hv),Band.pref]
  unfold H
  ring

/-- The coefficient of the plane Green kernel vanishes linearly at two. -/
theorem green_asymptotic :
    Tendsto (fun α => GraphKernel.greenConstant α / (2-α)) (𝓝[<] (2:ℝ)) (𝓝 (1/(2*π))) := by
  have ht : Tendsto (fun α : ℝ => α) (𝓝[<] (2:ℝ)) (𝓝 2) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := PV.coefficient_asymptotic.neg.div ht (by norm_num)
  rw [neg_neg,show π⁻¹ / 2 = 1/(2*π) by ring] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1:ℝ) < 2)] with α hα
  change -(PV.coefficient α / (2-α)) / α = _
  rw [coefficient_eq hα.1 hα.2]
  have ha := zero_lt_one.trans hα.1
  field_simp

/-- The strength of the singular frozen zero-frequency kernel is
asymptotic to half the distance to the endpoint. -/
theorem d_asymptotic :
    Tendsto (fun α => Band.d (α-1) / (2-α)) (𝓝[<] (2:ℝ)) (𝓝 (1/2)) := by
  let F := fun x : ℝ => 2^(x-1) * Gamma ((x-1)/2) / (4 * √π * Gamma ((1-(x-1))/2+1))
  have hG (x : ℝ) (hx : 0 < x) : ContinuousAt Gamma x :=
    (differentiableAt_Gamma (fun n => (neg_nonpos.mpr (Nat.cast_nonneg n)).trans_lt hx |>.ne')).continuousAt
  have h₁ : ContinuousAt (fun x : ℝ => Gamma ((x-1)/2)) 2 :=
    (hG (((2:ℝ)-1)/2) (by norm_num)).comp (f:=fun x : ℝ => (x-1)/2)
      (by fun_prop : ContinuousAt (fun x : ℝ => (x-1)/2) 2)
  have h₂ : ContinuousAt (fun x : ℝ => Gamma ((1-(x-1))/2+1)) 2 :=
    (hG ((1-((2:ℝ)-1))/2+1) (by norm_num)).comp (f:=fun x : ℝ => (1-(x-1))/2+1)
      (by fun_prop : ContinuousAt (fun x : ℝ => (1-(x-1))/2+1) 2)
  have hp : ContinuousAt (fun x : ℝ => (2:ℝ)^(x-1)) 2 := by fun_prop
  have hc : ContinuousAt F 2 := by
    refine (hp.mul h₁).div (continuousAt_const.mul h₂) ?_
    change 4 * √π * Gamma ((1-((2:ℝ)-1))/2+1) ≠ 0
    exact (mul_pos (by positivity) (Gamma_pos_of_pos (by norm_num))).ne'
  have he : F 2 = 1/2 := by
    unfold F
    rw [show (2:ℝ)-1=1 by norm_num,rpow_one,Gamma_one_half_eq,
      show ((1:ℝ)-1)/2+1=1 by norm_num,Gamma_one]
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    ring
  have h : Tendsto F (𝓝[<] (2:ℝ)) (𝓝 (F 2)) := hc.continuousWithinAt
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1:ℝ) < 2)] with α hα
  have hs : 0 < (1-(α-1))/2 := by linarith only [hα.2]
  change F α = Band.d (α-1) / (2-α)
  unfold F Band.d Band.pref
  rw [Gamma_add_one hs.ne',show 4 * √π * (((1-(α-1))/2) * Gamma ((1-(α-1))/2)) =
      (2 * √π * Gamma ((1-(α-1))/2)) * (2-α) by ring,
      div_mul_eq_div_div,div_mul_eq_mul_div]

end GsqgSingular.Riesz
