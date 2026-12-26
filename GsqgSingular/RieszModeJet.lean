/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszMixedJet
public import GsqgSingular.GraphKernelStrip
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Vertical derivatives of the horizontal Fourier error

The difference of the periodic and planar transforms is integrated
as one function. On the central interval its singular terms have
already cancelled. Outside the interval only the negative planar
tail remains. This formula makes sense even at zero separation,
where the two separate integrals would diverge.
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace GsqgSingular.Riesz

variable {α v x : ℝ}

/-- Error between the zero extension of a period and the full line. -/
def lineJet (α : ℝ) (n : ℕ) (v x : ℝ) : ℝ :=
  if |x| ≤ π then correctionJet α (List.replicate n .v) x v
  else -planeJet α (List.replicate n .v) x v

private theorem outside (hx : ¬ |x| ≤ π) : x ≠ 0 := by
  intro h
  exact hx (by rw [h,abs_zero]; exact pi_pos.le)

theorem lineJet_zero (ha : 1 < α) (hb : α < 2) (hv : |v| < π) (x : ℝ) :
    lineJet α 0 v x =
      (Icc (-π) π).indicator (fun t => periodicGreen α (t,v)) x - G α x v := by
  by_cases hx : |x| ≤ π
  · rw [lineJet,ite_eq_left hx,List.replicate_zero,correctionJet_nil ha hb
      (margin_cell hx) (margin_cell hv.le),indicator_of_mem (show x ∈ Icc (-π) π from abs_le.mp hx)]
    rfl
  · rw [lineJet,ite_eq_right hx,List.replicate_zero,planeJet_nil,
      indicator_of_notMem (show x ∉ Icc (-π) π from fun h => hx (abs_le.mpr h)),zero_sub]

theorem lineJet_measurable (ha : 1 < α) (hb : α < 2) (hv : |v| < π) (n : ℕ) :
    Measurable (lineJet α n v) := by
  let s : Set ℝ := {x | |x| ≤ π}
  have hm : MeasurableSet s := measurableSet_le continuous_abs.measurable measurable_const
  have h₁ : ContinuousOn (fun x => correctionJet α (List.replicate n .v) x v) s :=
    fun _ hx => (correctionJet_deriv ha hb (margin_cell hx) (margin_cell hv.le) _).1.continuousAt.continuousWithinAt
  have h₂ : ContinuousOn (fun x => -planeJet α (List.replicate n .v) x v) sᶜ :=
    fun _ hx => (planeJet_deriv α _ (GraphKernel.off_axis (outside hx) v)).1.neg.continuousAt.continuousWithinAt
  exact h₁.measurable_piecewise h₂ hm

theorem lineJet_deriv (ha : 1 < α) (hb : α < 2) (hv : |v| < π) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => lineJet α n t x) (lineJet α (n+1) v x) v := by
  by_cases hx : |x| ≤ π
  · simp only [lineJet,ite_eq_left hx,List.replicate_succ']
    exact (correctionJet_deriv ha hb (margin_cell hx) (margin_cell hv.le) _).2
  · simp only [lineJet,ite_eq_right hx,List.replicate_succ']
    exact (planeJet_deriv α _ (GraphKernel.off_axis (outside hx) v)).2.neg

def lineConstant (α : ℝ) := correctionConstant α * π^α + GraphKernel.greenConstant α

theorem lineConstant_pos (ha : 1 < α) (hb : α < 2) : 0 < lineConstant α :=
  add_pos_of_nonneg_of_pos (mul_nonneg (correctionConstant_nonneg ha hb) (by positivity))
    (GraphKernel.greenConstant_pos ha hb)

theorem lineJet_bound (ha : 1 < α) (hb : α < 2) (hv : |v| < π) (n : ℕ) (x : ℝ) :
    |lineJet α n v x| ≤ lineConstant α * 3^n * n.factorial * GraphKernel.tail α π x := by
  have hc := correctionConstant_nonneg ha hb
  have hg := GraphKernel.greenConstant_pos ha hb
  by_cases hx : |x| ≤ π
  · have h₁ := correctionJet_bound ha hb hx hv (List.replicate n .v)
    rw [List.length_replicate] at h₁
    rw [lineJet,ite_eq_left hx,GraphKernel.tail,Real.norm_eq_abs,max_eq_left hx,rpow_neg pi_pos.le]
    apply h₁.trans
    have hp : 0 < π^α := by positivity
    calc
      _ = correctionConstant α * π^α * 3^n * n.factorial * (π^α)⁻¹ := by field_simp
      _ ≤ _ := by unfold lineConstant; gcongr; exact le_add_of_nonneg_right hg.le
  · have h₁ := planeJet_bound ha hb (List.replicate n .v) (GraphKernel.off_axis (outside hx) v)
    rw [List.length_replicate] at h₁
    rw [lineJet,ite_eq_right hx,abs_neg]
    have hr := (le_of_not_ge hx).trans (GraphKernel.abs_first_le_radius x v)
    have ht : PV.radius (x,v)^(-α-(n:ℝ)) ≤ GraphKernel.tail α π x :=
      (rpow_le_rpow_of_exponent_le (by linarith [two_le_pi] : 1 ≤ PV.radius (x,v))
        (show -α-(n:ℝ) ≤ -α by simp)).trans (GraphKernel.majorant_le_tail ha pi_pos hr)
    refine h₁.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_)
    rw [← mul_assoc]
    have hn : 0 ≤ GraphKernel.tail α π x := by unfold GraphKernel.tail; positivity
    unfold lineConstant
    gcongr
    exact le_add_of_nonneg_left (by positivity)

/-- Integrable, uniform in frequency and separation. -/
def modeEnvelope (α : ℝ) (n : ℕ) (x : ℝ) :=
  lineConstant α * 3^n * n.factorial * GraphKernel.tail α π x

theorem modeEnvelope_integrable (ha : 1 < α) (n : ℕ) : Integrable (modeEnvelope α n) :=
  (GraphKernel.tail_mass ha pi_pos).1.const_mul _

def modeIntegrand (α ξ : ℝ) (n : ℕ) (v x : ℝ) := wave ξ x * (lineJet α n v x : ℂ)

theorem modeIntegrand_bound (ha : 1 < α) (hb : α < 2) (ξ : ℝ)
    (hv : |v| < π) (n : ℕ) (x : ℝ) :
    ‖modeIntegrand α ξ n v x‖ ≤ modeEnvelope α n x := by
  rw [modeIntegrand,norm_mul,wave_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact lineJet_bound ha hb hv n x

theorem modeIntegrand_integrable (ha : 1 < α) (hb : α < 2) (ξ : ℝ)
    (hv : |v| < π) (n : ℕ) : Integrable (modeIntegrand α ξ n v) := by
  have hw : Measurable (wave ξ) := by unfold wave; fun_prop
  exact Integrable.mono' (modeEnvelope_integrable ha n)
    (hw.mul (lineJet_measurable ha hb hv n).complex_ofReal).aestronglyMeasurable
    (Eventually.of_forall (modeIntegrand_bound ha hb ξ hv n))

def unitModeJet (α ξ : ℝ) (n : ℕ) (v : ℝ) := ∫ x : ℝ, modeIntegrand α ξ n v x

theorem unitModeJet_deriv (ha : 1 < α) (hb : α < 2) (ξ : ℝ)
    (hv : |v| < π) (n : ℕ) :
    HasDerivAt (unitModeJet α ξ n) (unitModeJet α ξ (n+1) v) v := by
  have hs : {y : ℝ | |y| < π} ∈ 𝓝 v :=
    continuous_abs.continuousAt.preimage_mem_nhds (gt_mem_nhds hv)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=modeIntegrand α ξ n) (F':=modeIntegrand α ξ (n+1)) hs
    (Eventually.mono hs fun _ ht => (modeIntegrand_integrable ha hb ξ ht n).aestronglyMeasurable)
    (modeIntegrand_integrable ha hb ξ hv n)
    (modeIntegrand_integrable ha hb ξ hv (n+1)).aestronglyMeasurable
    (Eventually.of_forall fun x _ ht => modeIntegrand_bound ha hb ξ ht (n+1) x)
    (modeEnvelope_integrable ha (n+1))
    (Eventually.of_forall fun x _ ht => (lineJet_deriv ha hb ht n x).ofReal_comp.const_mul _)).2

def modeConstant (α : ℝ) := lineConstant α * GraphKernel.tailMass α π

theorem modeConstant_pos (ha : 1 < α) (hb : α < 2) : 0 < modeConstant α := by
  have ht : 0 < α-1 := by linarith
  exact mul_pos (lineConstant_pos ha hb) (by unfold GraphKernel.tailMass; positivity)

theorem unitModeJet_bound (ha : 1 < α) (hb : α < 2) (ξ : ℝ)
    (hv : |v| < π) (n : ℕ) :
    ‖unitModeJet α ξ n v‖ ≤ modeConstant α * 3^n * n.factorial := by
  apply le_trans (norm_integral_le_integral_norm _)
  apply le_trans (integral_mono (modeIntegrand_integrable ha hb ξ hv n).norm
    (modeEnvelope_integrable ha n) (modeIntegrand_bound ha hb ξ hv n))
  unfold modeEnvelope modeConstant
  rw [integral_const_mul,(GraphKernel.tail_mass ha pi_pos).2]
  exact le_of_eq (by ring)

end GsqgSingular.Riesz
