module

public import GsqgSingular.PropagatorHigh

@[expose] public section

/-! # Vertical weights and their ratios in ev:weights and ev:wratio

Use Γ = Q^C₆, B = Q^C₇ and η = μ^d₀. The switch to the late
amplitude occurs at the common point -S, including equality.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set

variable {Γ B η r₀ h S t : ℝ} {i j : ℕ}

def activeAmplitude (r₀ h S t : ℝ) := if t < -S then 0 else amplitude r₀ h t

def jetWeight (B η r₀ h S : ℝ) (j : ℕ) (t : ℝ) :=
  B^(j+1) * amplitude r₀ h (-S) + (η⁻¹)^(j+1) * activeAmplitude r₀ h S t

theorem energyWeight_eq (ω r₀ h S t : ℝ) :
    energyWeight ω r₀ h S t = ω + activeAmplitude r₀ h S t := by
  unfold energyWeight activeAmplitude
  split <;> simp

theorem activeAmplitude_nonneg (hr : 0 ≤ r₀) (h S t : ℝ) :
    0 ≤ activeAmplitude r₀ h S t := by
  unfold activeAmplitude
  split
  · exact le_rfl
  · exact amplitude_nonneg hr _ _

theorem activeAmplitude_mono (hr : 0 ≤ r₀) (hh : 0 ≤ h) (S : ℝ) :
    Monotone (activeAmplitude r₀ h S) := by
  intro t u htu
  by_cases ht : t < -S
  · rw [activeAmplitude,ite_eq_left ht]
    exact activeAmplitude_nonneg hr _ _ _
  have hu := not_lt.mpr ((not_lt.mp ht).trans htu)
  rw [activeAmplitude,ite_eq_right ht,activeAmplitude,ite_eq_right hu]
  exact amplitude_mono hr hh htu

theorem energyWeight_mono (hr : 0 ≤ r₀) (hh : 0 ≤ h) (ω S : ℝ) :
    Monotone (energyWeight ω r₀ h S) := by
  intro t u htu
  rw [energyWeight_eq,energyWeight_eq]
  exact add_le_add le_rfl (activeAmplitude_mono hr hh S htu)

theorem jetWeight_mono (hr : 0 ≤ r₀) (hh : 0 ≤ h) (hη : 0 < η) (B S : ℝ) (j : ℕ) :
    Monotone (jetWeight B η r₀ h S j) := by
  intro t u htu
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (activeAmplitude_mono hr hh S htu) (by positivity))

theorem jetWeight_pos (hr : 0 < r₀) (hB : 0 < B) (hη : 0 < η) (h S : ℝ) (j : ℕ) (t : ℝ) :
    0 < jetWeight B η r₀ h S j t := by
  have he : 0 < amplitude r₀ h (-S) := mul_pos hr (Real.exp_pos _)
  have h₀ := activeAmplitude_nonneg hr.le h S t
  unfold jetWeight
  positivity

theorem energy_jet_ratio (hr : 0 ≤ r₀) (hη : 0 < η) (hΓ : Γ ≤ η * B) (h S t : ℝ) :
    energyWeight (Γ * amplitude r₀ h (-S)) r₀ h S t ≤ η * jetWeight B η r₀ h S 0 t := by
  rw [energyWeight_eq,jetWeight,Nat.zero_add,pow_one,pow_one,mul_add,← mul_assoc,
    ← mul_assoc η, mul_inv_cancel₀ hη.ne',one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hΓ (amplitude_nonneg hr h _)) le_rfl

private theorem power_step (hB : 1 ≤ B) (hstep : 1 ≤ η * B)
    (hij : i < j) : B^(i+1) ≤ η * B^(j+1) := by
  calc
    _ ≤ B^j := pow_le_pow_right₀ hB hij
    _ ≤ (η * B) * B^j := le_mul_of_one_le_left
      (pow_nonneg (zero_le_one.trans hB) _) hstep
    _ = _ := by rw [pow_succ' B j,mul_assoc]

theorem jet_ratio (hr : 0 ≤ r₀) (hη : 0 < η) (hη' : η ≤ 1)
    (hB : 1 ≤ B) (hstep : 1 ≤ η * B) (hij : i < j) (h S t : ℝ) :
    jetWeight B η r₀ h S i t ≤ η * jetWeight B η r₀ h S j t := by
  have h₁ := power_step hB hstep hij
  have h₂ := power_step (one_le_inv₀ hη |>.mpr hη')
    (mul_inv_cancel₀ hη.ne').ge hij
  unfold jetWeight
  rw [mul_add,← mul_assoc η,← mul_assoc η]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ (amplitude_nonneg hr _ _))
    (mul_le_mul_of_nonneg_right h₂ (activeAmplitude_nonneg hr _ _ _))

private theorem square_join {A D e r : ℝ} (he : 0 ≤ e) (her : e ≤ r) (hr : r ≤ r₀)
    (hD : 1 ≤ D) (hA : A^2 * e ≤ r₀) :
    (A*e + D*r)^2 ≤ 4 * D^2 * r₀ * r := by
  have hr₀ := he.trans her
  have hx : (A*e)^2 ≤ D^2 * r₀ * r := by
    calc
      (A*e)^2 = (A^2 * e) * e := by ring
      _ ≤ r₀ * r := mul_le_mul hA her he (hr₀.trans hr)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (hr₀.trans hr) (one_le_pow₀ hD)) hr₀
  have hy : (D*r)^2 ≤ D^2 * r₀ * r := by
    rw [mul_pow,sq r,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (sq_nonneg _)) hr₀
  linarith only [hx,hy,sq_nonneg (A*e-D*r)]

theorem amplitude_le (hr : 0 ≤ r₀) (hh : 0 ≤ h) (ht : t ≤ 0) :
    amplitude r₀ h t ≤ r₀ := by
  simpa only [amplitude,mul_zero,Real.exp_zero,mul_one] using amplitude_mono hr hh ht

/-- Squared energy weight on the closed late window, including -S. -/
theorem energy_weight_sq (hr : 0 ≤ r₀) (hh : 0 ≤ h) (ht : t ∈ Icc (-S) 0)
    (hΓ : Γ^2 * amplitude r₀ h (-S) ≤ r₀) :
    (energyWeight (Γ * amplitude r₀ h (-S)) r₀ h S t)^2 ≤
      4 * r₀ * amplitude r₀ h t := by
  rw [energyWeight,ite_eq_right ht.1.not_gt]
  simpa only [one_mul,one_pow,mul_one] using square_join (amplitude_nonneg hr h (-S))
    (amplitude_mono hr hh ht.1) (amplitude_le hr hh ht.2) le_rfl hΓ

theorem jet_weight_sq (hr : 0 ≤ r₀) (hh : 0 ≤ h) (ht : t ∈ Icc (-S) 0)
    (hη : 0 < η) (hη' : η ≤ 1)
    (hB : (B^(j+1))^2 * amplitude r₀ h (-S) ≤ r₀) :
    (jetWeight B η r₀ h S j t)^2 ≤
      4 * ((η⁻¹)^(j+1))^2 * r₀ * amplitude r₀ h t := by
  rw [jetWeight,activeAmplitude,ite_eq_right ht.1.not_gt]
  exact square_join (amplitude_nonneg hr h (-S)) (amplitude_mono hr hh ht.1)
    (amplitude_le hr hh ht.2) (one_le_pow₀ ((one_le_inv₀ hη).mpr hη')) hB

end GsqgSingular.Propagator
