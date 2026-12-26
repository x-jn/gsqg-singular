/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyDefs

@[expose] public section

/-!
# Differentiation of the physical norm

Use of the actual joint smoothness on the closed slab permits
differentiation before the time-dependent scaling. The derivative
of the width contributes at most five times its logarithmic rate
for the H⁶ norm, or ten times that rate for the squared norm.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Real Topology ContDiff
namespace GsqgSingular.GlobalEnergy
open LocalComparison UniformDecay

variable {S t s δ : ℝ} {e : Path} {d : ℝ → ℝ}

theorem path_reg (he : Regular S e) (δ : ℝ) (w : Word) :
    Regular S (fun t => jet δ w (e t)) := by
  induction w with
  | nil => exact he
  | cons i w ih => exact ih.spatial_reg (δ • axis i)

theorem time_step (he : Regular S e) (ht : t ∈ Ioo 0 S) (δ : ℝ) (i : Bool) :
    time S (fun r => step δ i (e r)) t = step δ i (time S e t) := by
  let v := δ • axis i
  have ht' := Ioo_subset_Icc_self ht
  have h₁ := he.spatial_reg v
  have h₂ := he.time_reg
  have hu := h₁.time_reg.slice ht'
  have hv := step_reg (h₂.slice ht') δ i
  apply FourierUnique.fourier_injective hu.1.continuous hv.1.continuous hu.2 hv.2
  intro k
  let m : ℂ := Complex.I * ((v.1 : ℂ) * k.1 + (v.2 : ℂ) * k.2)
  have hq : ∀ᶠ r in 𝓝 t, fourier (spatial v e r) k = m * fourier (e r) k := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
    exact Parseval.directional ((he.slice hr).1.of_le (by simp)) (he.periodic _ hr) _ k
  have ha := (h₁.coeff_deriv k ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hb := ((he.coeff_deriv k ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)).const_mul m
  exact (ha.unique (hb.congr_of_eventuallyEq hq)).trans
    (Parseval.directional ((h₂.slice ht').1.of_le (by simp)) (h₂.periodic _ ht') _ k).symm

theorem time_jet (he : Regular S e) (ht : t ∈ Ioo 0 S) (δ : ℝ) (w : Word) :
    time S (fun r => jet δ w (e r)) t = jet δ w (time S e t) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    exact (time_step (path_reg he δ w) ht δ i).trans (congrArg (step δ i) ih)

theorem mass_deriv (he : Regular S e) (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun r => mass (e r)) (2 * pair (e t) (time S e t)) t := by
  unfold pair
  rw [← integral_const_mul]
  refine EnergyUnique.deriv_integral (F := fun r x => e r x ^ 2)
    (D := fun r x => 2 * (e r x * time S e r x))
    ((he.smooth.continuousOn.pow 2).mono (prod_mono_right (subset_univ _)))
    ((continuousOn_const.mul (he.smooth.continuousOn.mul he.time_reg.smooth.continuousOn)).mono
      (prod_mono_right (subset_univ _))) ?_ ht
  intro r hr x _
  have h := (he.time_deriv (Ioo_subset_Icc_self hr) x).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  exact (h.pow 2).congr_deriv (by simp [mul_assoc])

theorem mass_smul (a : ℝ) (f : Field) : mass (a • f) = a ^ 2 * mass f := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]

theorem pair_bismul (a : ℝ) (f g : Field) : pair (a • f) (a • g) = a ^ 2 * pair f g := by
  unfold pair
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem power_deriv (hd : HasDerivAt d s t) (hp : 0 < d t) (n : ℕ) :
    HasDerivAt (fun r => d r ^ n) ((n:ℝ) * d t ^ n * (s / d t)) t := by
  apply (hd.pow n).congr_deriv
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, pow_succ]
    field_simp


def piece (δ : ℝ) (f : Field) (w : Word) : ℝ :=
  mass (jet δ w f) / δ ^ 2

theorem piece_deriv (he : Regular S e) (ht : t ∈ Ioo 0 S)
    (hd : HasDerivAt d s t) (hp : 0 < d t) (w : Word) :
    HasDerivAt (fun r => piece (d r) (e r) w)
      (2 * pair (jet (d t) w (e t)) (jet (d t) w (time S e t)) / d t ^ 2 +
        2 * ((w.length : ℝ) - 1) * (s / d t) * piece (d t) (e t) w) t := by
  have ht' := Ioo_subset_Icc_self ht
  have h₁ := mass_deriv (path_reg he 1 w) ht
  rw [time_jet he ht] at h₁
  have h₂ := power_deriv hd hp w.length
  have h₃ := (((h₂.pow 2).mul h₁).div (hd.pow 2) (sq_pos_of_pos hp).ne')
  have hq : ∀ᶠ r in 𝓝 t, piece (d r) (e r) w =
      ((d r ^ w.length) ^ 2 * mass (jet 1 w (e r))) / d r ^ 2 := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
    rw [piece, jet_scale (he.slice hr), mass_smul]
  apply (h₃.congr_of_eventuallyEq hq).congr_deriv
  rw [piece, jet_scale (he.slice ht') (d t) w, jet_scale (he.time_reg.slice ht') (d t) w,
    pair_bismul, mass_smul]
  norm_num
  field_simp
  ring

theorem piece_continuous (he : Regular S e) (hd : ContinuousOn d (Icc 0 S))
    (hp : ∀ r ∈ Icc 0 S, 0 < d r) (w : Word) :
    ContinuousOn (fun r => piece (d r) (e r) w) (Icc 0 S) := by
  apply ((((hd.pow w.length).pow 2).mul (mass_continuous (path_reg he 1 w))).div
    (hd.pow 2) (fun r hr => (sq_pos_of_pos (hp r hr)).ne')).congr
  intro r hr
  change piece (d r) (e r) w = (d r ^ w.length)^2 * mass (jet 1 w (e r)) / d r^2
  rw [piece, jet_scale (he.slice hr) (d r) w, mass_smul]

theorem energy_eq (δ : ℝ) (f : Field) :
    energy δ f = ∑ w ∈ indices 6, piece δ f w := by
  rw [energy, Finset.sum_div]
  rfl

theorem energy_continuous (he : Regular S e) (hd : ContinuousOn d (Icc 0 S))
    (hp : ∀ r ∈ Icc 0 S, 0 < d r) :
    ContinuousOn (fun r => energy (d r) (e r)) (Icc 0 S) := by
  simp_rw [energy_eq]
  exact continuousOn_finsetSum _ (fun w _ => piece_continuous he hd hp w)

theorem energy_slope (he : Regular S e) (ht : t ∈ Ioo 0 S)
    (hd : HasDerivAt d s t) (hp : 0 < d t) :
    ∃ D, HasDerivAt (fun r => energy (d r) (e r)) D t ∧
      D ≤ 2 * ((∑ w ∈ indices 6, pair (jet (d t) w (e t))
        (jet (d t) w (time S e t))) / d t ^ 2) +
      10 * |s / d t| * energy (d t) (e t) := by
  simp_rw [energy_eq]
  refine ⟨_, HasDerivAt.fun_sum (u := indices 6) (A := fun w r => piece (d r) (e r) w)
    (fun w _ => piece_deriv he ht hd hp w), ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc,
    Finset.mul_sum]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro w hw
  have hw' : (w.length:ℝ) ≤ 6 := by exact_mod_cast indices_length hw
  have h₁ : |2 * ((w.length : ℝ) - 1)| ≤ 10 := by
    have h₂ : 0 ≤ (w.length:ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (mass_nonneg _) (sq_nonneg _))
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)

end GsqgSingular.GlobalEnergy
