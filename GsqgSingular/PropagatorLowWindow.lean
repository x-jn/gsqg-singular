module

public import GsqgSingular.PropagatorLowBand
public import GsqgSingular.HyperplaneCompare

@[expose] public section

/-! # Low-frequency moving solution on the two-window schedule

This is the norm conversion from the selected solution of ev:select
to the common extended path in ev:lv. The input bounds involve the
energy norm of the graph before multiplication by λ k.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Hyperplane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k f F L P Q S r₀ h a s₀ aI Λ Γ C D : ℝ} {M : ℕ}
    {G X : ℝ → Pair E} {lam : ℝ → ℝ}

theorem moving_low (hk : k ∈ Ioc 0 (7/2)) (hf : 0 < f) (hF : f ≤ F)
    (hL : 1 ≤ L) (hp : 1 ≤ P) (hQ : 0 < Q) (hS : 0 < S)
    (he : -S ∈ Icc s₀ 0) (hs : -(Q^2) ≤ s₀) (hr : 0 < r₀)
    (hΓ : 1 ≤ Γ) (hD₀ : 0 ≤ D) (hD : D ≤ Γ) (hC : 0 ≤ C) (hΛ : 0 ≤ Λ)
    (haI : 0 ≤ aI) (ha : 0 ≤ a)
    (hlI : ∀ r ∈ Icc s₀ (-S), lam r ∈ Icc 0 Λ)
    (hlJ : ∀ r ∈ Icc (-S) 0, lam r ∈ Icc 0 (2*f))
    (hi : IntervalIntegrable (fun r => (lam r * k) • G r) volume s₀ 0)
    (hgI : ∀ᵐ r ∂volume.restrict (Icc s₀ (-S)),
      Real.exp (movingRadius f P Q S r * k) * (1 + |k|)^M *
        (Real.sqrt 2 * ‖G r‖) ≤ 2 * (Γ * amplitude r₀ h (-S)) * aI)
    (hgJ : ∀ᵐ r ∂volume.restrict (Icc (-S) 0),
      Real.exp (movingRadius f P Q S r * k) * (1 + |k|)^M *
        (Real.sqrt 2 * ‖G r‖) ≤ r₀ * amplitude r₀ h r * a)
    (hselect : ∀ I J : ℝ, 0 ≤ I → 0 ≤ J →
      (∀ᵐ r, r ∈ Icc s₀ (-S) → ‖(lam r * k) • G r‖ ≤ I) →
      StarSource (f*k) (radius h r₀) (-S) 0 J (fun r => (lam r * k) • G r) →
      TwoBounds s₀ (-S) 0 (C * cost L (1/L^40) k) D I J (radius h r₀) X) :
    let V := vSup (-(Q^2)) (movingRadius f P Q S)
      (energyWeight (Γ * amplitude r₀ h (-S)) r₀ h S) M k (fun t => X (max s₀ t))
    0 ≤ V ∧ V ≤ (lowFactor M F * (C+1) * (14*F+2)) * linearCost L P k * r₀ * a +
      lowFactor M F * D * (7*Λ) * Γ * aI := by
  have hp₀ := zero_lt_one.trans_le hp
  have hF₀ := hf.trans_le hF
  have hΓ₀ := zero_lt_one.trans_le hΓ
  have hw := amplitude_nonneg hr.le h (-S)
  have hI : 0 ≤ (7*Λ) * (Γ * amplitude r₀ h (-S)) * aI := by positivity
  have hJ : 0 ≤ (14*F+2) * r₀ * a := by positivity
  have hx := hselect _ _ hI hJ
    (moving_early_source hk hf hp₀ hQ hS he hs hlI hgI)
    (moving_late_source hk hf hF hp₀ hQ hS he hs hlJ hi hgJ)
  rw [cost_eq (zero_lt_one.trans_le hL) P (by rw [abs_of_pos hk.1]; exact hk.2)] at hx
  exact ev_lv_moving_low M ⟨hk.1.le,hk.2⟩ hf hF hL hp hQ hS he hs hΓ hD₀ hD hC
    (by positivity : 0 ≤ 7*Λ) haI hJ hr le_rfl le_rfl hx.early hx.late

theorem moving_low_power {n d b : ℕ} (hQ : 1 ≤ Q) (hF : 7 * lowFactor M F ≤ Q) :
    lowFactor M F * Q^d * (7 * Q^n) * Q^b ≤ Q^(d+n+b+1) := by
  have hq := zero_lt_one.trans_le hQ
  rw [pow_succ',pow_add,pow_add]
  convert mul_le_mul_of_nonneg_right hF
    (show 0 ≤ Q ^ d * Q ^ n * Q ^ b by positivity) using 1
  ring

end GsqgSingular.Propagator
