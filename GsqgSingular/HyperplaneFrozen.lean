/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/EvolutionFrozen.lean
   and Gsqg/EvolutionDuhamel.lean, commit 5315524442723829cee65b04dccfa85617ac1f0a.
   CC BY 4.0. The bounds here apply to the real two-time flow, with
   arbitrary ordered endpoints and an integrable source. -/
module

public import GsqgSingular.HyperplaneStar
public import GsqgSingular.PropagatorFrozen
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Frozen integral estimates for `ev:short`

The two integration lengths add to the full window length. Estimating
the two weighted integrands suffices, including when the spectral rate
equals the weight exponent.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set Filter GsqgSingular.Propagator

variable {E : Type*} [NormedAddCommGroup E]
variable {a t u κ h r₀ N M C D : ℝ} {ρ : ℝ → ℝ} {F G : ℝ → Pair E}

def radius (h r₀ r : ℝ) := r₀ * Real.exp (h * r)

theorem radius_pos (hr₀ : 0 < r₀) (h r : ℝ) : 0 < radius h r₀ r :=
  mul_pos hr₀ (Real.exp_pos _)

theorem radius_continuous (h r₀ : ℝ) : Continuous (radius h r₀) :=
  continuous_const.mul (continuous_const.mul continuous_id).rexp

theorem radius_shift (h r₀ r s : ℝ) :
    Real.exp (h * (s - r)) * radius h r₀ r = radius h r₀ s := by
  rw [radius, radius, mul_left_comm, ← Real.exp_add, mul_sub, sub_add_cancel]

/-- An essential bound relative to the time weight. -/
structure StarSource (κ : ℝ) (ρ : ℝ → ℝ) (a t N : ℝ) (F : ℝ → Pair E) : Prop where
  integrable : IntervalIntegrable F volume a t
  bound : ∀ᵐ r, r ∈ Icc a t → star κ (F r) ≤ N * ρ r

theorem StarSource.of_ae (hat : a ≤ t) (hκ : 0 < κ)
    (hρ : ContinuousOn ρ (Icc a t)) (hF : AEStronglyMeasurable F (volume.restrict (Icc a t)))
    (hb : ∀ᵐ r, r ∈ Icc a t → star κ (F r) ≤ N * ρ r) :
    StarSource κ ρ a t N F := by
  refine ⟨?_, hb⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hat]
  refine ((continuousOn_const (c := N)).mul hρ).integrableOn_Icc.mono' hF ?_
  filter_upwards [ae_restrict_of_ae hb, ae_restrict_mem measurableSet_Icc] with r hr hr'
  exact (norm_le_star hκ (F r)).trans (hr hr')

theorem StarSource.add (hF : StarSource κ ρ a t N F) (hG : StarSource κ ρ a t M G)
    (hκ : 0 < κ) : StarSource κ ρ a t (N + M) (F + G) := by
  refine ⟨hF.integrable.add hG.integrable, ?_⟩
  filter_upwards [hF.bound, hG.bound] with r hf hg hr
  rw [Pi.add_apply, add_mul]
  exact (star_add hκ _ _).trans (add_le_add (hf hr) (hg hr))

variable [InnerProductSpace ℝ E] [CompleteSpace E]
variable {L : ℝ → Pair E →L[ℝ] Pair E} {P : Pair E →L[ℝ] Pair E}
variable {hL : ContinuousOn L (Icc a t)}

/-- Forward growth on the complement of the chosen range and backward
growth on the range. The zero projection is allowed. -/
structure SplitGrowth (hL : ContinuousOn L (Icc a t)) (P : Pair E →L[ℝ] Pair E)
    (κ h D : ℝ) : Prop where
  coeff : 0 ≤ D
  forward : ∀ s ∈ Icc a t, ∀ r ∈ Icc a s, ∀ x,
    ‖flow hL r s (x - P x)‖ ≤ D * Real.exp (h * (s - r)) * star κ x
  backward : ∀ s ∈ Icc a t, ∀ r ∈ Icc s t, ∀ x,
    ‖flow hL r s (P x)‖ ≤ D * Real.exp (h * (s - r)) * star κ x

/-- The output estimate used in the perturbative argument. -/
def FrozenEstimate (hL : ContinuousOn L (Icc a t)) (P : Pair E →L[ℝ] Pair E)
    (κ : ℝ) (ρ : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ N, 0 ≤ N → ∀ F : ℝ → Pair E, ∀ hF : StarSource κ ρ a t N F,
    ∀ s ∈ Icc a t, ‖frozen hL P hF.integrable s‖ ≤ C * N * ρ s

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem star_row {r s : ℝ} {x y : Pair E} (hD : 0 ≤ D)
    (hx : star κ x ≤ N * radius h r₀ r)
    (hy : ‖y‖ ≤ D * Real.exp (h * (s - r)) * star κ x) :
    ‖y‖ ≤ D * N * radius h r₀ s := by
  refine hy.trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq ?_)
  rw [mul_mul_mul_comm, radius_shift]

/-- Both time integrals in `ev:frozen` are genuine Bochner integrals. -/
theorem frozen_integrable (hL : ContinuousOn L (Icc a t)) (P : Pair E →L[ℝ] Pair E)
    (hF : IntervalIntegrable F volume a t) (hu : u ∈ Icc a t) :
    IntervalIntegrable (fun r => flow hL r u (F r - P (F r))) volume a u ∧
    IntervalIntegrable (fun r => flow hL r u (P (F r))) volume u t := by
  have hp := map_integrable P hF
  exact ⟨(duhamel_integrable hL hu (hF.sub hp)).mono_set
    (uIcc_subset_uIcc_left (Icc_subset_uIcc hu)), (duhamel_integrable hL hu hp).mono_set
    (uIcc_subset_uIcc (Icc_subset_uIcc hu) right_mem_uIcc)⟩

/-- The integral cost is exactly the row bound times one window length. -/
theorem SplitGrowth.estimate (hG : SplitGrowth hL P κ h D) (r₀ : ℝ) :
    FrozenEstimate hL P κ (radius h r₀) (D * (t - a)) := by
  intro N _ F hF s hs
  have hi := frozen_integrable hL P hF.integrable hs
  let C := D * N * radius h r₀ s
  have hlo : ‖∫ r in a..s, flow hL r s (F r - P (F r))‖ ≤ (s - a) * C := by
    refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
    have hci : IntervalIntegrable (fun _ => C) volume a s := intervalIntegrable_const
    refine (intervalIntegral.integral_mono_ae_restrict hs.1 hi.1.norm hci ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hF.bound] with r hr hf
      exact star_row hG.coeff (hf (Icc_subset_Icc_right hs.2 hr)) (hG.forward s hs r hr _)
    · rw [intervalIntegral.integral_const, smul_eq_mul]
  have hhi : ‖∫ r in s..t, flow hL r s (P (F r))‖ ≤ (t - s) * C := by
    refine (intervalIntegral.norm_integral_le_integral_norm hs.2).trans ?_
    have hci : IntervalIntegrable (fun _ => C) volume s t := intervalIntegrable_const
    refine (intervalIntegral.integral_mono_ae_restrict hs.2 hi.2.norm hci ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hF.bound] with r hr hf
      exact star_row hG.coeff (hf (Icc_subset_Icc_left hs.1 hr)) (hG.backward s hs r hr _)
    · rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [frozen_eq hL P hF.integrable hs]
  refine (norm_sub_le _ _).trans ((add_le_add hlo hhi).trans_eq ?_)
  unfold C
  ring

theorem FrozenEstimate.mono (hc : FrozenEstimate hL P κ ρ C)
    (hρ : ∀ s ∈ Icc a t, 0 < ρ s) (hle : C ≤ D) :
    FrozenEstimate hL P κ ρ D :=
  fun N hN F hF s hs => (hc N hN F hF s hs).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hN) (hρ _ hs).le)

end GsqgSingular.Hyperplane
