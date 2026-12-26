/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripPulse
public import GsqgSingular.PacketBudgetWave

@[expose] public section

/-!
# Strong norm bounds at arbitrary order

Bounds may use the time supremum of each degree after division by the
weight. This covers a moving radius and time weights proportional to
an amplitude power.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open PacketBudget
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {α ε ω μ : ℝ} {m p : ℕ} {ν : Measure ℝ} {W : Weights T} {Z : Coeff}
    {φ : ℝ → ℝ} {f : ℝ → ℂ}

variable {j : ℕ} {r : C(T, ℝ)} {Ω ρ B r₀ : ℝ}

theorem envelope_cost (hω : ∀ t, W.ω t ≤ Ω) (hΩ : 0 ≤ Ω) (hρ : ∀ t, W.ρ t ≤ ρ)
    (hB : 0 ≤ B) (hr : ∀ t, |r t|^j / W.w t ≤ B) (k : ℤ)
    (u : Jet (domain ε) m) (v : C(T, Jet (domain ε) m))
    (hv : ∀ t, v t = (r t:ℂ)^j • u) :
    W.envelope k v ≤ (1+Ω)^m * B * (spatial ρ m k * ‖u‖) := by
  refine W.envelope_le _ _ (mul_nonneg (by positivity)
    (mul_nonneg (PacketBudget.spatial_nonneg _ _ _) (norm_nonneg _))) ?_
  intro t
  have hp : P (W.ω t) k ≤ (1+Ω)*P 1 k := by
    refine (P_mono (hω t) _).trans ?_
    unfold P
    nlinarith [abs_nonneg (k:ℝ)]
  have ha : Real.exp (W.ρ t * |(k:ℝ)|) ≤ Real.exp (ρ * |(k:ℝ)|) :=
    Real.exp_monotone (mul_le_mul_of_nonneg_right (hρ t) (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left (A_le (W.ω_pos _).le _ _) (W.factor_pos _ _).le).trans ?_
  rw [hv t, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, factor]
  calc
    _ = Real.exp (W.ρ t * |(k:ℝ)|) * P (W.ω t) k ^ m *
        (|r t|^j / W.w t) * ‖u‖ := by ring
    _ ≤ Real.exp (ρ * |(k:ℝ)|) * ((1+Ω)*P 1 k) ^ m * B * ‖u‖ := by
      have hw := W.w_pos t
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul ha
        (pow_le_pow_left₀ (P_nonneg (W.ω_pos t).le _) hp m)
        (pow_nonneg (P_nonneg (W.ω_pos t).le _) _) (Real.exp_pos _).le)
        (hr t) (by positivity) (mul_nonneg (Real.exp_pos _).le
          (pow_nonneg ((P_nonneg (W.ω_pos t).le _).trans hp) _))) (norm_nonneg _)
    _ = _ := by rw [mul_pow, spatial]; ring

theorem norm_shellWave (hν : Integers ν) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hω : ∀ t, W.ω t ≤ Ω) (hΩ : 0 ≤ Ω) (hρ : ∀ t, W.ρ t ≤ ρ)
    (hB : 0 ≤ B) (hr : ∀ t, |r t|^j / W.w t ≤ B) :
    ‖shellWave W hν m hZ r j‖ ≤ (1+Ω)^m * B * formNorm ε ρ m m Z j := by
  rw [shellWave, formNorm, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_atom, ← jet_norm m h₀ hε (hZ j k)]
  exact envelope_cost hω hΩ hρ hB hr k _ _ (fun _ => rfl)

theorem norm_pair (hν : Integers ν) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hω : ∀ t, W.ω t ≤ Ω) (hΩ : 0 ≤ Ω) (hρ : ∀ t, W.ρ t ≤ ρ)
    (hB : 0 ≤ B) (hr : ∀ t, |r t| / W.w t ≤ B) :
    ‖wave W hν m hZ r 1‖ ≤ (1+Ω)^m * B * formNorm ε ρ m m Z 1 := by
  rw [wave_one]
  exact norm_shellWave hν m hZ h₀ hε hω hΩ hρ hB fun t => by simpa using hr t

omit [CompactSpace T] in
theorem weight_one (hw : ∀ t, W.w t = 1) (hr : ∀ t, |r t| ≤ r₀) (j : ℕ) (t : T) :
    |r t|^j / W.w t ≤ r₀^j := by
  rw [hw t, div_one]
  exact pow_le_pow_left₀ (abs_nonneg _) (hr t) j

omit [CompactSpace T] in
theorem weight_power (d : ℕ) (hw : ∀ t, |r t|^d ≤ W.w t)
    (hr : ∀ t, |r t| ≤ r₀) (hj : d ≤ j) (t : T) :
    |r t|^j / W.w t ≤ r₀^(j-d) := by
  rw [div_le_iff₀ (W.w_pos t)]
  calc
    |r t|^j = |r t|^(j-d) * |r t|^d := by rw [← pow_add, Nat.sub_add_cancel hj]
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hr t) _) (hw t)
      (by positivity) (pow_nonneg ((abs_nonneg _).trans (hr t)) _)

theorem norm_weighted_degree (hν : Integers ν) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hω : ∀ t, W.ω t ≤ Ω) (hΩ : 0 ≤ Ω) (hρ : ∀ t, W.ρ t ≤ ρ)
    (hB : 1 ≤ B) (hr₀ : 0 ≤ r₀) (hr : ∀ t, |r t|^j / W.w t ≤ r₀^j) :
    ‖shellWave W hν m hZ r j‖ ≤ (1+Ω)^m * (r₀^j * weighted B (formNorm ε ρ m m Z) j) := by
  refine (norm_shellWave hν m hZ h₀ hε hω hΩ hρ (pow_nonneg hr₀ _) hr).trans ?_
  rw [mul_assoc, weighted]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_mul_of_one_le_left
  · exact Finset.sum_nonneg fun k _ => mul_nonneg
      (PacketBudget.spatial_nonneg _ _ _) ((hZ j k).size_nonneg h₀ hε)
  · exact one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ hB)

end GsqgSingular.Carrier.Lift
