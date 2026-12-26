/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.SharpTrainAnnulus
public import GsqgSingular.SharpTrainEffective

@[expose] public section

/-!
# A moving annulus estimate at the critical Sobolev order

The coefficient of the annular logarithm is the Euclidean 2π. The
bounding disk and exterior are both estimated using the finite-set
Cauchy estimate from SharpTrainInterpolation.
-/

noncomputable section
open Set Real
namespace GsqgSingular.SharpTrain

variable {α R S z : ℝ} {f : Field} {θ : Path}

def criticalWeight (α : ℝ) (k : Mode) := (1 + freq k ^ 2) ^ (1+α)

/-- The inhomogeneous H^(1+α) norm, with normalized torus measure. -/
def critical (α : ℝ) (f : Field) :=
  √(∑' k, criticalWeight α k * ‖fourier f k‖^2)

def normThree (f : Field) := √(hsEnergy 3 (fourier f))

theorem critical_nonneg (α : ℝ) (f : Field) : 0 ≤ critical α f := sqrt_nonneg _

theorem criticalWeight_pos (α : ℝ) (k : Mode) : 0 < criticalWeight α k := by
  unfold criticalWeight
  positivity

theorem criticalWeight_le (hu : α ≤ 2) (k : Mode) : criticalWeight α k ≤ hsWeight 3 k := by
  rw [hsWeight, ← Real.rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) (by push_cast; linarith)

theorem critical_summable (hu : α ≤ 2) (hf : SmoothPeriodic f) :
    Summable (fun k => criticalWeight α k * ‖fourier f k‖^2) :=
  (Wiener.summable_hs hf 3).of_nonneg_of_le
    (fun k => mul_nonneg (criticalWeight_pos α k).le (sq_nonneg _))
    (fun k => mul_le_mul_of_nonneg_right (criticalWeight_le hu k) (sq_nonneg _))

theorem critical_continuous (hu : α ≤ 2) (h : UniformDecay.Regular S θ) :
    ContinuousOn (fun t => critical α (θ t)) (Icc 0 S) := by
  obtain ⟨D,hD,hd⟩ := h.bound (2*3)
  obtain ⟨C,hC⟩ := h.envelope_bound 0
  refine (continuousOn_tsum (f := fun k t => criticalWeight α k * ‖fourier (θ t) k‖^2)
    (fun k => continuousOn_const.mul ((h.coeff_smooth k).continuousOn.norm.pow 2))
    (hD.mul_right C) ?_).sqrt
  intro k t ht
  rw [Real.norm_of_nonneg (mul_nonneg (criticalWeight_pos α k).le (sq_nonneg _))]
  have hw := (mul_le_mul_of_nonneg_right ((criticalWeight_le hu k).trans
    (Galerkin.Rate.weight_le 3 k)) (norm_nonneg _)).trans (hd k t ht)
  have hn := (Decay.norm_fourier_le (θ t) k).trans (hC t ht)
  rw [sq, ← mul_assoc]
  exact mul_le_mul hw hn (norm_nonneg _)
    ((mul_nonneg (criticalWeight_pos _ _).le (norm_nonneg _)).trans hw)

private theorem low (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f) (hR : 1 ≤ R)
    (s : Finset Mode) (hr : ∀ k ∈ s, freq k ≤ R) :
    ∑ k ∈ s, freq k ^ α * ‖fourier f k‖ ≤
      18 / (2-α) * R^(1+α) * √(scalarSq f) := by
  have hp := zero_lt_one.trans_le hR
  have hd := sub_pos.mpr hu
  have h := (scalar_sum hf).summable.sum_le_tsum s (fun k _ => sq_nonneg _)
  rw [(scalar_sum hf).tsum_eq] at h
  have he : (∑ k ∈ s, (max R (freq k) ^ 3 * ‖fourier f k‖)^2) ≤
      (R^3)^2 * scalarSq f := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg _))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k hk => by rw [max_eq_left (hr k hk),mul_pow])
  refine (finite_scaled ha hu f hR s).trans
    ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt he) (by positivity)).trans_eq ?_)
  rw [sqrt_mul (sq_nonneg _), sqrt_sq (by positivity : 0 ≤ R^3),
    show R^(1+α) = R^(-(2-α)) * R^3 by
      rw [← rpow_natCast, ← rpow_add hp]; congr 1; push_cast; ring]
  ring

private theorem high (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f) (hS : 1 ≤ S)
    (s : Finset Mode) (hs : ∀ k ∈ s, S ≤ freq k) :
    ∑ k ∈ s, freq k ^ α * ‖fourier f k‖ ≤
      18 / (2-α) * S^(-(2-α)) * normThree f := by
  have hp := zero_lt_one.trans_le hS
  have hd := sub_pos.mpr hu
  rw [div_mul_eq_mul_div]
  refine (finite_scaled ha hu f hS s).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply sqrt_le_sqrt
  refine le_trans (Finset.sum_le_sum ?_) ((Wiener.summable_hs hf 3).sum_le_tsum s
    (fun k _ => mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _)))
  intro k hk
  rw [max_eq_right (hs k hk),mul_pow,hsWeight, ← pow_mul, Nat.mul_comm, pow_mul]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) _) (sq_nonneg _)

private theorem local_weight (ha : 1 < α) (k : Mode) (hk : 0 < freq k) :
    freq k ^ α ≤ 1 / freq k * √(criticalWeight α k) := by
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hk]
  have hα : 0 < 1+α := by linarith
  apply le_sqrt_of_sq_le
  rw [show freq k ^ α * freq k = freq k ^ (1+α) by rw [rpow_add hk,rpow_one,mul_comm],
    ← rpow_mul_natCast hk.le, mul_comm (1+α), rpow_mul hk.le, rpow_natCast]
  exact rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) hα.le

private theorem middle (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f)
    (hR : 0 < R) (hrs : R ≤ S) (s : Finset Mode)
    (hr : ∀ k ∈ s, R ≤ freq k) (hs : ∀ k ∈ s, freq k ≤ S) :
    ∑ k ∈ s, freq k ^ α * ‖fourier f k‖ ≤
      √(2*π*(log S-log R)+annulusError) * critical α f := by
  let U (k : Mode) := 1 / freq k
  let V (k : Mode) := √(criticalWeight α k) * ‖fourier f k‖
  have hU : √(∑ k ∈ s, U k^2) ≤ √(2*π*(log S-log R)+annulusError) := by
    apply sqrt_le_sqrt
    simp only [U,div_pow,one_pow]
    exact annulus hR hrs s hr hs
  have hV : √(∑ k ∈ s, V k^2) ≤ critical α f := by
    apply sqrt_le_sqrt
    simp only [V,mul_pow,sq_sqrt (criticalWeight_pos _ _).le]
    exact (critical_summable hu.le hf).sum_le_tsum s
      (fun k _ => mul_nonneg (criticalWeight_pos _ _).le (sq_nonneg _))
  refine le_trans ?_ ((Real.sum_mul_le_sqrt_mul_sqrt s U V).trans
    (mul_le_mul hU hV (sqrt_nonneg _) (sqrt_nonneg _)))
  refine Finset.sum_le_sum (fun k hk => ?_)
  dsimp only [V]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (local_weight ha k (hR.trans_le (hr k hk))) (norm_nonneg _)

theorem split_control (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f)
    (hR : 1 ≤ R) (hrs : R ≤ S) :
    (wiener α f).toReal ≤
      18 / (2-α) * R^(1+α) * √(scalarSq f) +
      √(2*π*(log S-log R)+annulusError) * critical α f +
      18 / (2-α) * S^(-(2-α)) * normThree f := by
  rw [← Wiener.tsum_eq ha hu.le hf]
  refine (Wiener.summable ha hu.le hf).tsum_le_of_sum_le (fun s => ?_)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun k => freq k ≤ S),
    ← Finset.sum_filter_add_sum_filter_not _ (fun k => freq k ≤ R)]
  refine add_le_add (add_le_add (low ha hu hf hR _ ?_)
    (middle ha hu hf (zero_lt_one.trans_le hR) hrs _ ?_ ?_))
    (high ha hu hf (hR.trans hrs) _ ?_)
  · exact fun _ hk => (Finset.mem_filter.mp hk).2
  · exact fun _ hk => le_of_not_ge (Finset.mem_filter.mp hk).2
  · exact fun _ hk => (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
  · exact fun _ hk => le_of_not_ge (Finset.mem_filter.mp hk).2

def criticalSlope (α : ℝ) := 3/(1+α)
def criticalFactor (α : ℝ) := (3/2)*√(2*π/(2-α))
def criticalPad (α : ℝ) := annulusError / (2*π/(2-α))
def criticalRemainder (α L : ℝ) := 27 / (2-α) * (√L + 1)
def criticalConstant (α : ℝ) := 2*√(criticalSlope α) / criticalFactor α

theorem criticalSlope_pos (ha : 1 < α) : 0 < criticalSlope α := by
  have h : 0 < 1+α := by linarith
  unfold criticalSlope
  positivity

theorem criticalFactor_pos (hu : α < 2) : 0 < criticalFactor α := by
  have h := sub_pos.mpr hu
  unfold criticalFactor
  positivity

theorem criticalConstant_pos (ha : 1 < α) (hu : α < 2) : 0 < criticalConstant α :=
  div_pos (mul_pos (by norm_num) (sqrt_pos.2 (criticalSlope_pos ha))) (criticalFactor_pos hu)

theorem criticalPad_pos (hu : α < 2) : 0 < criticalPad α := by
  have hd := sub_pos.mpr hu
  exact div_pos annulusError_pos (by positivity)

theorem criticalRemainder_pos (hu : α < 2) (L : ℝ) : 0 < criticalRemainder α L := by
  have hd := sub_pos.mpr hu
  unfold criticalRemainder
  positivity

/-- The low and high costs are balanced at exp(z). Increasing z reduces
the width of the intervening annulus by exactly the indicated amount. -/
theorem moving_annulus (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f)
    (hy : 0 < normThree f) (hz : 0 ≤ z) (hfz : criticalSlope α * z ≤ log (normThree f)) :
    (3/2) * (wiener α f).toReal ≤
      criticalFactor α * critical α f *
        √(log (normThree f) - criticalSlope α * z + criticalPad α) +
      criticalRemainder α (scalarSq f) * exp z := by
  have hα : 0 < 1+α := by linarith
  have hd := sub_pos.mpr hu
  let R := exp (z/(1+α))
  let S := exp ((log (normThree f)-z)/(2-α))
  have hR : 1 ≤ R := one_le_exp (div_nonneg hz hα.le)
  have he : log S - log R = (log (normThree f) - criticalSlope α * z)/(2-α) := by
    unfold R S criticalSlope
    rw [log_exp, log_exp]
    field_simp
    ring
  have hrs : R ≤ S := by
    apply (log_le_log_iff (exp_pos _) (exp_pos _)).mp
    apply sub_nonneg.mp
    rw [he]
    exact div_nonneg (sub_nonneg.mpr hfz) hd.le
  have h₁ : R^(1+α) = exp z := by
    unfold R
    rw [← exp_mul, div_mul_cancel₀ _ hα.ne']
  have h₂ : S^(-(2-α)) * normThree f = exp z := by
    unfold S
    rw [← exp_mul,
      show (log (normThree f)-z)/(2-α) * -(2-α) = z-log (normThree f) by field_simp; ring,
      exp_sub,exp_log hy,div_mul_cancel₀ _ hy.ne']
  have h₃ : 2*π*(log S-log R)+annulusError =
      (2*π/(2-α)) * (log (normThree f) - criticalSlope α * z + criticalPad α) := by
    rw [he, mul_add, criticalPad, mul_div_cancel₀ _ (by positivity)]
    ring
  have h := split_control ha hu hf hR hrs
  rw [h₁,h₃,sqrt_mul (by positivity : 0 ≤ 2*π/(2-α)), mul_assoc (18/(2-α)) _ (normThree f),
    h₂] at h
  unfold criticalFactor criticalRemainder
  exact (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (3:ℝ)/2)).trans_eq (by ring)


theorem criticalConstant_eq (ha : 1 < α) (hu : α < 2) :
    criticalConstant α = 4 / √(2*π) * √((2-α)/(3*(1+α))) := by
  have hd := sub_pos.mpr hu
  have hα : 0 < 1+α := by linarith
  apply (sq_eq_sq₀ (criticalConstant_pos ha hu).le (by positivity)).mp
  simp only [criticalConstant,criticalSlope,criticalFactor,div_pow,mul_pow,
    sq_sqrt (by positivity : 0 ≤ 3/(1+α)),
    sq_sqrt (by positivity : 0 ≤ 2*π/(2-α)),
    sq_sqrt (by positivity : 0 ≤ 2*π),
    sq_sqrt (by positivity : 0 ≤ (2-α)/(3*(1+α)))]
  field_simp
  ring

end GsqgSingular.SharpTrain
