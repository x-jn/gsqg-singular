module

public import GsqgSingular.PropagatorLow
public import GsqgSingular.PropagatorWeightScale

@[expose] public section

/-! # Initial and extended jet bounds in ev:linear

Only frequencies up to 7/2 have a possible nonzero trace. The uniform
bound for their analytic multiplier transfers to every time in the
common horizon. On the moving strips this requires one fixed extra
power of Q in the gap to C₇. The first strip uses the factor μ^d₀.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set

variable {f F P Q S T k u s R I G L d C₆ C₇ η μ Γ B r₀ h V aI D : ℝ}
    {M j : ℕ} {J ρ : ℝ → ℝ}

theorem jetFactor_le (M j : ℕ) (k : ℝ) :
    (1 + |k|)^(M-j) ≤ vFactor M k := by
  have h : 1 ≤ 1 + |k| := le_add_of_nonneg_right (abs_nonneg _)
  have h₂ : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  exact (pow_le_pow_right₀ h (Nat.sub_le M j)).trans
    (le_mul_of_one_le_right (by positivity) h₂)

/-- Uniform multiplier for a trace at bounded frequency, with zero
trace at high frequency. Valid for every radius below the initial one. -/
theorem weighted_trace (M j : ℕ) (hf : 0 < f) (hF : f ≤ F) (hp : 1 ≤ P)
    (hk : 0 ≤ k) (hR : R ≤ baseRadius f P) (hJ : 0 ≤ J s) (hi : J s ≤ I)
    (hz : 7/2 < k → J s = 0) :
    Real.exp (R*k) * (1 + |k|)^(M-j) * J s ≤ lowFactor M F * I := by
  rcases le_or_gt k (7/2) with he | he
  · exact mul_le_mul ((mul_le_mul_of_nonneg_left (jetFactor_le M j k)
      (Real.exp_pos _).le).trans (low_factor_le M hf hF hp ⟨hk,he⟩ hR)) hi hJ
      (lowFactor_nonneg M F)
  rw [hz he,mul_zero]
  exact mul_nonneg (lowFactor_nonneg M F) (hJ.trans hi)

/-- The constant extension across the left endpoint preserves the
early jet estimate up to one multiplier depending only on M and F. -/
theorem earlyjet_extension (M j : ℕ) (hf : 0 < f) (hF : f ≤ F) (hp : 1 ≤ P)
    (hk : 0 ≤ k) (hs : s ≤ -S) (hr : 0 ≤ ρ s) (hR : ∀ r ∈ Icc u (-S), ρ r ≤ baseRadius f P)
    (hJ : 0 ≤ J s) (hz : 7/2 < k → J s = 0)
    (hi : ∀ r ∈ Icc s (-S), Real.exp (ρ r*k) * (1 + |k|)^(M-j) * J r ≤ I) :
    ∀ r ∈ Icc u (-S), Real.exp (ρ r*k) * (1 + |k|)^(M-j) * J (max s r) ≤
      (1 + lowFactor M F) * I := by
  have hi₀ : J s ≤ I := by
    have he := Real.one_le_exp_iff.mpr (mul_nonneg hr hk)
    have h₁ := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg k) : 1 ≤ 1 + |k|)
      (n := M-j)
    exact (le_mul_of_one_le_left hJ (one_le_mul_of_one_le_of_one_le he h₁)).trans
      (hi s (left_mem_Icc.mpr hs))
  have hI := hJ.trans hi₀
  intro r ht
  rw [add_mul,one_mul]
  rcases le_total r s with he | he
  · rw [max_eq_left he]
    exact (weighted_trace M j hf hF hp hk (hR r ht) hJ hi₀ hz).trans
      (le_add_of_nonneg_left hI)
  rw [max_eq_right he]
  exact (hi r ⟨he,ht.2⟩).trans
    (le_add_of_nonneg_right (mul_nonneg (lowFactor_nonneg M F) hI))

/-- One power of Q covers the fixed multiplier and the factor 4/μ,
uniformly in the frequency. -/
theorem moving_jet_gap (hL : 1 ≤ L) (hl : 41 ≤ Real.log L) (hG : 4*G ≤ L)
    (hd : d + C₆ + 1 ≤ C₇) :
    let Q := Real.exp ((Real.log L)^2)
    G * Q^d * Q^C₆ ≤ (1/L^40)/4 * Q^C₇ := by
  let Q := Real.exp ((Real.log L)^2)
  have hQ : 1 ≤ Q := Real.one_le_exp (sq_nonneg _)
  have hq := zero_lt_one.trans_le hQ
  have hp : L^41 ≤ Q := scale_dominates_power hL (by norm_num; exact hl)
  have hL₀ := zero_lt_one.trans_le hL
  have hb : G ≤ (1/L^40)/4 * Q := by
    calc
      _ ≤ (1/L^40)/4 * L^41 := by field_simp; linarith only [hG]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  calc
    G * Q^d * Q^C₆ = G * Q^(d+C₆) := by rw [Real.rpow_add hq,mul_assoc]
    _ ≤ (1/L^40)/4 * Q * Q^(d+C₆) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = (1/L^40)/4 * Q^(d+C₆+1) := by
      rw [Real.rpow_add hq (d+C₆) 1,Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hQ hd) (by positivity)

theorem moving_jet_initial {A : ℝ} (hr : 0 < r₀) (hμ : 0 ≤ μ) (hη : 0 < η)
    (hB : 1 ≤ B) (hV : 0 ≤ V) (haI : 0 ≤ aI) (hA : V ≤ A)
    (hg : D * Γ ≤ μ/4 * B)
    (hi : ∀ r ∈ Icc u (-S), Real.exp (ρ r*k) * (1 + |k|)^(M-j) * J (max s r) ≤
      D * (Γ * amplitude r₀ h (-S)) * (V+aI)) :
    ∀ r ∈ Icc u (-S), Real.exp (ρ r*k) * (1 + |k|)^(M-j) * J (max s r) ≤
      (μ/4 * A + μ/4 * aI) * jetWeight B η r₀ h S j r := by
  have h₀ := amplitude_nonneg hr.le h (-S)
  have h₁ : 0 ≤ A := hV.trans hA
  have h₂ : B ≤ B^(j+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hB (show 1 ≤ j+1 from Nat.succ_le_succ
      (Nat.zero_le j))
  intro r ht
  refine (hi r ht).trans ?_
  calc
    _ = (D*Γ) * (V+aI) * amplitude r₀ h (-S) := by ring
    _ ≤ (μ/4 * B) * (A+aI) * amplitude r₀ h (-S) := mul_le_mul_of_nonneg_right
      (mul_le_mul hg (add_le_add hA le_rfl) (by positivity)
        (mul_nonneg (by positivity) (zero_le_one.trans hB))) h₀
    _ = (μ/4 * A + μ/4 * aI) * (B * amplitude r₀ h (-S)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h₂ h₀).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (activeAmplitude_nonneg hr.le h S r)))) (by positivity)

/-- First strip analogue of the C₇ gap. -/
theorem first_jet_gap {n : ℕ} (hL : 1 ≤ L) (hG₀ : 0 ≤ G)
    (hG : 4*G ≤ L) (hn : 2 ≤ n) : G * (1/L^40)^n ≤ (1/L^40)/4 := by
  have hL₀ := zero_lt_one.trans_le hL
  have hμ : 1/L^40 ≤ 1 :=
    (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hL)).trans_eq one_div_one
  have h₀ : 4*G ≤ L^40 := hG.trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 40))
  calc
    _ ≤ G * (1/L^40)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) hμ hn) hG₀
    _ ≤ _ := by field_simp; linarith only [h₀]

theorem first_jet_initial {A : ℝ} (hr : 0 < r₀) (hμ : 0 ≤ μ) (hη : 0 < η) (hη' : η ≤ 1)
    (hV : 0 ≤ V) (hA : V ≤ A) (hg : G * η ≤ μ/4)
    (hi : Real.exp (ρ (-T)*k) * (1 + |k|)^(M-j) * J (-T) ≤ G * r₀ * V) :
    ∀ r ∈ Icc (-T) (-T), Real.exp (ρ r*k) * (1 + |k|)^(M-j) * J (max (-T) r) ≤
      (μ/4 * A + 0) * ((η⁻¹)^(j+1) * r₀) := by
  intro r ht
  rw [ht.2.antisymm ht.1,max_self,add_zero]
  have hG : G ≤ μ/4 * η⁻¹ := by rw [← div_eq_mul_inv]; exact (le_div_iff₀ hη).mpr hg
  have hη₁ : η⁻¹ ≤ (η⁻¹)^(j+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ ((one_le_inv₀ hη).mpr hη')
      (Nat.succ_le_succ (Nat.zero_le j))
  refine hi.trans ?_
  calc
    _ ≤ (μ/4 * (η⁻¹)^(j+1)) * r₀ * A :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hG.trans
        (mul_le_mul_of_nonneg_left hη₁ (by positivity))) hr.le) hA hV (by positivity)
    _ = _ := by ring

end GsqgSingular.Propagator
