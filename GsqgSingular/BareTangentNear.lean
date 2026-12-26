/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentIntegral
public import GsqgSingular.PVCommutator

@[expose] public section

/-!
# The physical potential and the short-range estimate

Multiply the physical convolution by δ^(α−2). A change of integration
variables is then unnecessary. For the inner mask, shifting all frozen
test directions at once costs at most (1+ε)^m. There is no factor
depending on the spatial derivatives of the moving frame.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Real
namespace GsqgSingular.BareTangent

open PV (radius radius_nonneg nearMass near_integrable near_integral core)
open PV.Convolution (mask green green_eq square_le square_zero masked_integrable
  squareVelocity squareVelocity_eq)

def Parallel (S : Set Point) (V : Point → Set Point) (r ε : ℝ) : Prop :=
  ∀ z ∈ S, ∀ y, radius y ≤ 2*r → z-y ∈ S → ∀ v ∈ V z, (1+ε)⁻¹ • v ∈ V (z-y)

def innerConstant (α : ℝ) :=
  nearMass α 2 * |PV.coefficient α / α| * 2

/-- Dimensionless potential with physical cutoff radius r. -/
def potential (α δ r : ℝ) (O : Point →L[ℝ] Point) (f : Field) : Field :=
  (δ ^ (α-2)) • convolution (mask r O * green α) f

variable {α δ h r ε M A : ℝ} {O : Point →L[ℝ] Point} {f : Field}
variable {S : Set Point} {V : Point → Set Point} {m k : ℕ}

theorem innerConstant_nonneg (hb : α < 2) : 0 ≤ innerConstant α :=
  mul_nonneg (mul_nonneg (PV.nearMass_pos hb (by norm_num : (0:ℝ) < 2)).le (abs_nonneg _))
    (by norm_num)

theorem kernel_integrable (hb : α < 2) (hr : 0 < r) (hO : ∀ z, radius (O z) = radius z) :
    Integrable (mask r O * green α) := by
  simpa only [mul_one] using
    (masked_integrable hb hr hO (g := fun _ => 1) continuous_const)

theorem potential_regular (δ : ℝ) (hb : α < 2) (hr : 0 < r)
    (hO : ∀ z, radius (O z) = radius z) (hf : SmoothPeriodic f) :
    SmoothPeriodic (potential α δ r O f) := by
  have hu := (convolution_jets (kernel_integrable hb hr hO) hf).1
  exact ⟨hu.1.const_smul (δ^(α-2)), fun x q => by
    simp only [potential, Pi.smul_apply, hu.2 x q]⟩

theorem potential_jet (δ : ℝ) (hb : α < 2) (hr : 0 < r)
    (hO : ∀ z, radius (O z) = radius z) (hf : SmoothPeriodic f)
    (z : Point) (v : Fin k → Point) :
    iteratedFDeriv ℝ k (potential α δ r O f) z v =
      δ ^ (α-2) * ∫ y : Point, (mask r O * green α) y * iteratedFDeriv ℝ k f (z-y) v := by
  have hu := convolution_jets (kernel_integrable hb hr hO) hf
  rw [potential, iteratedFDeriv_const_smul_apply (hu.1.1.of_le (by simp)).contDiffAt,
    smul_apply, smul_eq_mul, hu.2]

theorem potential_velocity (δ : ℝ) (ha : 1 < α) (hb : α < 2) (hr : 0 < r)
    (hO : ∀ z, radius (O z) = radius z) (hf : SmoothPeriodic f) (x : Point) :
    Synthesis.rotatedGradient (potential α δ r O f) x =
      δ ^ (α-2) • squareVelocity α r O f x := by
  have hj (u : Point) : fderiv ℝ (potential α δ r O f) x u =
      δ ^ (α-2) * ∫ y : Point, (mask r O * green α) y * fderiv ℝ f (x-y) u := by
    simpa only [iteratedFDeriv_succ_apply_right, iteratedFDeriv_zero_apply] using
      potential_jet δ hb hr hO hf x (fun _ : Fin 1 => u)
  obtain ⟨hi, he⟩ := squareVelocity_eq ha hb hr hO (hf.1.of_le (by simp)) x
  rw [he]
  refine Prod.ext ?_ ?_
  · rw [Prod.smul_fst, fst_integral hi]
    simp [Synthesis.rotatedGradient, hj, integral_neg]
  · rw [Prod.smul_snd, snd_integral hi]
    simp [Synthesis.rotatedGradient, hj]

theorem shift_bound (hA : 0 ≤ A) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (he : (1+ε)^m ≤ 2) (hs : tsupport f ⊆ S)
    (hp : Parallel S V r ε) (hF : Bound S V A m f M) (hk : k ≤ m)
    {z : Point} (hz : z ∈ S) (v : Fin k → Point) (hv : ∀ i, v i ∈ V z)
    {y : Point} (hy : radius y ≤ 2*r) :
    |iteratedFDeriv ℝ k f (z-y) v| ≤ 2 * (M * weight A k) := by
  by_cases hw : z-y ∈ S
  · have hu := jet_transfer hF hw hk (show 0 < 1+ε by positivity) v
      (fun i => hp z hz y hy hw _ (hv i))
    have ht : (1+ε)^k ≤ 2 := (pow_le_pow_right₀ (by linarith : 1 ≤ 1+ε) hk).trans he
    exact hu.trans (mul_le_mul_of_nonneg_right ht (mul_nonneg hM (weight_nonneg hA _)))
  have hu : iteratedFDeriv ℝ k f (z-y) = 0 := by
    by_contra hn
    exact hw (hs (support_iteratedFDeriv_subset (𝕜 := ℝ) k hn))
  rw [hu, zero_apply, abs_zero]
  exact mul_nonneg (by norm_num) (mul_nonneg hM (weight_nonneg hA _))

/-- A local L¹ bound. No differentiability of the input is required here. -/
theorem inner_integral (hb : α < 2) (hr : 0 < r)
    (hO : ∀ z, radius (O z) = radius z) {g : Field}
    (_hM : 0 ≤ M) (hg : ∀ y, radius y ≤ 2*r → |g y| ≤ 2*M) :
    |∫ y, (mask r O * green α) y * g y| ≤ innerConstant α * r^(2-α) * M := by
  have h2 : 0 < 2*r := by positivity
  have hzero : ∀ y, y ∉ core (2*r) → (mask r O * green α) y * g y = 0 := by
    intro y hy
    have hy' : 2*r < radius y := lt_of_not_ge hy
    have hm : mask r O y = 0 := by
      apply square_zero
      change 2 ≤ radius (r⁻¹ • O y)
      rw [euclidean_smul, hO, abs_of_pos (inv_pos.mpr hr), le_inv_mul_iff₀ hr]
      linarith
    simp [hm]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← Real.norm_eq_abs]
  let L := |PV.coefficient α / α| * (2*M)
  refine (norm_integral_le_of_norm_le ((near_integrable hb h2).mul_const L) ?_).trans_eq ?_
  swap
  · rw [integral_mul_const, near_integral hb h2]
    unfold L innerConstant nearMass
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
    ring
  filter_upwards [ae_restrict_mem (PV.core_measurable (2*r))] with y hy
  have hm : |mask r O y| ≤ 1 := square_le _
  have hn := Real.rpow_nonneg (radius_nonneg y) (-α)
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_mul, green_eq, abs_mul, abs_neg,
    abs_of_nonneg hn]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hm (by positivity)) (hg y hy)
    (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold L
  ring

theorem inner_bound (hb : α < 2) (hδ : 0 < δ) (hh : 0 < h)
    (hO : ∀ z, radius (O z) = radius z) (hf : SmoothPeriodic f)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hε : 0 ≤ ε) (he : (1+ε)^m ≤ 2)
    (hs : tsupport f ⊆ S) (hp : Parallel S V (δ*h) ε) (hF : Bound S V A m f M) :
    Bound S V A m (potential α δ (δ*h) O f) (innerConstant α * h^(2-α) * M) := by
  intro k hk z hz v hv
  have hr := mul_pos hδ hh
  have hu := inner_integral (g := fun y => iteratedFDeriv ℝ k f (z-y) v) hb hr hO (mul_nonneg hM (weight_nonneg hA k))
    (fun _ hy => shift_bound hA hM hε he hs hp hF hk hz v hv hy)
  rw [potential_jet δ hb hr hO hf, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hδ _)]
  refine (mul_le_mul_of_nonneg_left hu (Real.rpow_pos_of_pos hδ _).le).trans_eq ?_
  have hcancel : δ^(α-2) * δ^(2-α) = 1 := by
    rw [← Real.rpow_add hδ, show α-2+(2-α) = 0 by ring, Real.rpow_zero]
  rw [Real.mul_rpow hδ.le hh.le]
  linear_combination (innerConstant α * h^(2-α) * M * weight A k) * hcancel

end GsqgSingular.BareTangent
