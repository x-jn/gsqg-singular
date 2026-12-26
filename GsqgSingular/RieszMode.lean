/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszModeJet
public import GsqgSingular.RieszCutoff
public import GsqgSingular.RieszHorizontal

@[expose] public section

/-!
# Horizontal transform of the scaled periodic potential

At a nonzero separation, the ordinary, absolutely convergent transform
equals the frozen kernel plus an error smooth through zero. The bound
for each vertical derivative of the error holds for every real frequency
with the same constant, so also on every compatible periodic sublattice.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace GsqgSingular.Riesz

variable {α δ v L : ℝ}

/-- Transform integrand in the scaled period. -/
def periodicIntegrand (α δ k v x : ℝ) :=
  wave k x * ((δ^α * periodicGreen α (δ*x,δ*v) : ℝ) : ℂ)

def periodicMode (α L δ k v : ℝ) :=
  ∫ x in Icc (-(L/2)) (L/2), periodicIntegrand α δ k v x

def modeErrorJet (α δ k : ℝ) (n : ℕ) (v : ℝ) :=
  δ^(α-1+(n:ℝ)) • unitModeJet α (k/δ) n (δ*v)

/-- The error is defined directly at v = 0 by the cancelled formula. -/
def modeError (α δ k : ℝ) := modeErrorJet α δ k 0

private theorem wave_scale (hδ : 0 < δ) (k x : ℝ) :
    wave (k/δ) (δ*x) = wave k x := by
  unfold wave
  congr 1
  push_cast
  have he : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  field_simp

private theorem period_interval (hδ : 0 < δ) (hper : δ*L = 2*π) (x : ℝ) :
    δ*x ∈ Icc (-π) π ↔ x ∈ Icc (-(L/2)) (L/2) := by
  change -π ≤ δ*x ∧ δ*x ≤ π ↔ -(L/2) ≤ x ∧ x ≤ L/2
  rw [← abs_le,← abs_le,abs_mul,abs_of_pos hδ,show π=δ*(L/2) by linarith,
    mul_le_mul_iff_right₀ hδ]

private theorem scaled_line (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (k : ℝ) (hv : |δ*v| < π) :
    (Icc (-(L/2)) (L/2)).indicator (periodicIntegrand α δ k v) =
      (fun x => wave k x * (G α x v:ℂ)) +
      δ^α • (fun x => modeIntegrand α (k/δ) 0 (δ*v) (δ*x)) := by
  funext x
  rw [Pi.add_apply,Pi.smul_apply,modeIntegrand,wave_scale hδ,lineJet_zero ha hb hv,
    Complex.real_smul,← scale_plane α hδ x v]
  by_cases hx : x ∈ Icc (-(L/2)) (L/2)
  · rw [indicator_of_mem hx,indicator_of_mem ((period_interval hδ hper x).mpr hx),periodicIntegrand]
    push_cast
    ring
  · rw [indicator_of_notMem hx,indicator_of_notMem (mt (period_interval hδ hper x).mp hx)]
    push_cast
    ring

/-- Every nonzero separation in the open vertical cell gives an honest
Lebesgue integral. -/
theorem periodicMode_integrable (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (k : ℝ) (hv : |δ*v| < π) (hne : v ≠ 0) :
    IntegrableOn (periodicIntegrand α δ k v) (Icc (-(L/2)) (L/2)) := by
  rw [← integrable_indicator_iff measurableSet_Icc,scaled_line ha hb hδ hper k hv]
  exact (horizontal_integrable ha hb k hne).add
    (((modeIntegrand_integrable ha hb (k/δ) hv 0).comp_mul_left' hδ.ne').smul _)

/-- Exact comparison with the frozen kernel, including k = 0. -/
theorem periodicMode_eq (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (k : ℝ) (hv : |δ*v| < π) (hne : v ≠ 0) :
    periodicMode α L δ k v = (Band.G (α-1) |k| |v|:ℂ) + modeError α δ k v := by
  have hi : Integrable (fun x => δ^α • modeIntegrand α (k/δ) 0 (δ*v) (δ*x)) :=
    ((modeIntegrand_integrable ha hb (k/δ) hv 0).comp_mul_left' hδ.ne').smul (δ^α)
  rw [periodicMode,← integral_indicator measurableSet_Icc,scaled_line ha hb hδ hper k hv]
  simp only [Pi.add_apply,Pi.smul_apply]
  rw [integral_add (horizontal_integrable ha hb k hne) hi,horizontal ha hb k hne]
  congr 1
  rw [integral_smul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hδ),
    smul_smul,← div_eq_mul_inv,← rpow_sub_one hδ.ne',modeError,modeErrorJet,Nat.cast_zero,add_zero,unitModeJet]

theorem modeErrorJet_deriv (ha : 1 < α) (hb : α < 2)
    (hδ : 0 < δ) (k : ℝ) (hv : |δ*v| < π) (n : ℕ) :
    HasDerivAt (modeErrorJet α δ k n) (modeErrorJet α δ k (n+1) v) v := by
  have hd := (unitModeJet_deriv ha hb (k/δ) hv n).scomp v ((hasDerivAt_id' v).const_mul δ)
  have he := hd.const_smul (δ^(α-1+(n:ℝ)))
  rw [mul_one,smul_smul,← rpow_add_one hδ.ne'] at he
  unfold modeErrorJet
  rw [Nat.cast_add,Nat.cast_one,← add_assoc]
  exact he

theorem modeError_eq_jet (ha : 1 < α) (hb : α < 2)
    (hδ : 0 < δ) (k : ℝ) (n : ℕ) (hv : |δ*v| < π) :
    iteratedDeriv n (modeError α δ k) v = modeErrorJet α δ k n v := by
  induction n generalizing v with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    apply HasDerivAt.deriv
    apply (modeErrorJet_deriv ha hb hδ k hv n).congr_of_eventuallyEq
    have hc : ContinuousAt (fun y : ℝ => |δ*y|) v := by fun_prop
    filter_upwards [hc.eventually (gt_mem_nhds hv)] with y hy
    exact ih hy

theorem modeError_hasDerivAt (ha : 1 < α) (hb : α < 2)
    (hδ : 0 < δ) (k : ℝ) (hv : |δ*v| < π) (n : ℕ) :
    HasDerivAt (iteratedDeriv n (modeError α δ k))
      (iteratedDeriv (n+1) (modeError α δ k) v) v := by
  rw [modeError_eq_jet ha hb hδ k _ hv]
  apply (modeErrorJet_deriv ha hb hδ k hv n).congr_of_eventuallyEq
  have hc : ContinuousAt (fun y : ℝ => |δ*y|) v := by fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds hv)] with y hy
  exact modeError_eq_jet ha hb hδ k n hy

theorem modeError_bound_delta (ha : 1 < α) (hb : α < 2)
    (hδ : 0 < δ) (k : ℝ) (hv : |δ*v| < π) (n : ℕ) :
    ‖iteratedDeriv n (modeError α δ k) v‖ ≤
      δ^(α-1+(n:ℝ)) * (modeConstant α * 3^n * n.factorial) := by
  rw [modeError_eq_jet ha hb hδ k n hv,modeErrorJet,norm_smul,
    Real.norm_of_nonneg (rpow_pos_of_pos hδ _).le]
  exact mul_le_mul_of_nonneg_left (unitModeJet_bound ha hb _ hv n) (by positivity)

/-- Full vertical hierarchy, with the gain L^{-(α-1)} in order zero. -/
theorem modeError_bound (ha : 1 < α) (hb : α < 2)
    (hδ : 0 < δ) (hL : 0 < L) (hper : δ*L = 2*π) (k : ℝ) (hv : |v| < L/2) (n : ℕ) :
    ‖iteratedDeriv n (modeError α δ k) v‖ ≤
      (modeConstant α * (2*π)^(α-1)) * (6*π)^n * n.factorial * L^(1-α-(n:ℝ)) := by
  have hy : |δ*v| < π := by
    rw [abs_mul,abs_of_pos hδ]
    linarith only [hper,mul_lt_mul_of_pos_left hv hδ]
  apply le_trans (modeError_bound_delta ha hb hδ k hy n)
  rw [(eq_div_iff hL.ne').mpr hper,div_rpow two_pi_pos.le hL.le,rpow_add two_pi_pos,rpow_natCast,
    show 1-α-(n:ℝ) = -(α-1+(n:ℝ)) by ring,rpow_neg hL.le,
    show 6*π = (2*π)*3 by ring,mul_pow (2*π) 3]
  exact le_of_eq (by ring)

end GsqgSingular.Riesz
