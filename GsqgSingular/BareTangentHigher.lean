/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentAffine

@[expose] public section

/-!
# Scaled Gevrey jets imply the affine probe error bounds

A derivative of order r ≥ 2 brings r factors from the enlarged test
body. These are charged to the r−1 powers of the small scale ratio.
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.BareTangent
open PV.Convolution (component)

variable {δ R h C ρ ε : ℝ} {r L : ℕ} {U : Point → Point} {z : Point} {W : Set Point}

/-- Only orders from two up to L are used. -/
def ScaledJets (U : Point → Point) (z : Point) (δ C ρ : ℝ) (L : ℕ) : Prop :=
  ∀ r, 2 ≤ r → r ≤ L →
    δ^((r:ℝ)-1) * ‖iteratedFDeriv ℝ r U z‖ ≤
      C^r * (r.factorial:ℝ)^2 * ρ^(r-1)

theorem scaledJets_exp {Q a : ℝ}
    (h : ∀ r : ℕ, 2 ≤ r →
      δ^((r:ℝ)-1) * ‖iteratedFDeriv ℝ r U z‖ ≤
        Q^(6*r) * (r.factorial:ℝ)^2 * Real.exp (a * ((r:ℝ)-1))) :
    ScaledJets U z δ (Q^6) (Real.exp a) L := by
  intro r hr _
  rw [← pow_mul, ← Real.exp_natCast_mul, Nat.cast_sub (by omega : 1 ≤ r),
    Nat.cast_one, mul_comm ((r:ℝ)-1)]
  exact h r hr

private theorem jet_scalar (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hΩ : 1 ≤ C*(L:ℝ)^2*(h*R)) (hε : (1+R)*(C*(L:ℝ)^2*(h*R))^2*ρ ≤ ε)
    (hr : 2 ≤ r) (hrL : r ≤ L) :
    (1+R) * (C^r * (r.factorial:ℝ)^2 * ρ^(r-1)) * (h*R)^r ≤ ε^(r-1) := by
  have hf : (r.factorial:ℝ) ≤ (L:ℝ)^r := by
    exact_mod_cast (Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left hrL r)
  have hp : 1+R ≤ (1+R)^(r-1) :=
    le_self_pow₀ (by linarith) (by omega)
  have hv : (C*(L:ℝ)^2*(h*R))^r ≤ ((C*(L:ℝ)^2*(h*R))^2)^(r-1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hΩ (by omega)
  calc
    _ ≤ (1+R) * (C^r * ((L:ℝ)^r)^2 * ρ^(r-1)) * (h*R)^r := by gcongr
    _ = (1+R) * (C*(L:ℝ)^2*(h*R))^r * ρ^(r-1) := by
      rw [mul_pow (C*(L:ℝ)^2) (h*R), mul_pow C ((L:ℝ)^2), pow_right_comm (L:ℝ) r 2]
      ring
    _ ≤ ((1+R)*((C*(L:ℝ)^2*(h*R))^2)*ρ)^(r-1) := by
      rw [mul_pow _ ρ, mul_pow (1+R)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hp hv (by positivity)
        (by positivity)) (by positivity)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hε _

theorem component_jet (hU : ContDiff ℝ ∞ U) (i : Bool) (v : Fin r → Point) :
    |iteratedFDeriv ℝ r (fun y => component i (U y)) z v| ≤
      ‖iteratedFDeriv ℝ r U z v‖ := by
  cases i
  · change |iteratedFDeriv ℝ r ((ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ U) z v| ≤ _
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ hU.contDiffAt (by simp)]
    have he := norm_fst_le (iteratedFDeriv ℝ r U z v)
    rw [Real.norm_eq_abs] at he
    exact he
  · change |iteratedFDeriv ℝ r ((ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ U) z v| ≤ _
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ hU.contDiffAt (by simp)]
    have he := norm_snd_le (iteratedFDeriv ℝ r U z v)
    rw [Real.norm_eq_abs] at he
    exact he

theorem higher_of_scaled (hU : ContDiff ℝ ∞ U) (hδ : 0 < δ)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hΩ : 1 ≤ C*(L:ℝ)^2*(h*R)) (hε : (1+R)*(C*(L:ℝ)^2*(h*R))^2*ρ ≤ ε)
    (hjet : ScaledJets U z δ C ρ L) (hout : ∀ v ∈ W, ‖v‖ ≤ h*R*δ) (i : Bool) :
    Higher W z L (fun y => component i (U y)) (δ/(1+R)) ε := by
  intro r hr hrL v hv
  have h₁ : (∏ j, ‖v j‖) ≤ (h*R*δ)^r := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun j => ‖v j‖)
      (g := fun _ => h*R*δ) (fun _ _ => norm_nonneg _) (fun j _ => hout _ (hv j))
  have h₂ := hjet r hr hrL
  rw [Real.rpow_sub hδ, Real.rpow_natCast, Real.rpow_one] at h₂
  have h₃ : 0 < 1+R := by positivity
  calc
    _ ≤ ‖iteratedFDeriv ℝ r U z v‖ := component_jet hU i v
    _ ≤ ‖iteratedFDeriv ℝ r U z‖ * (h*R*δ)^r :=
      ((iteratedFDeriv ℝ r U z).le_opNorm v).trans
        (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
    _ = δ/(1+R) * ((1+R) * (δ^r / δ * ‖iteratedFDeriv ℝ r U z‖) * (h*R)^r) := by
      rw [mul_pow (h*R) δ]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ h₃.le)
        (by positivity)).trans (jet_scalar hC hρ hh hR hΩ hε hr hrL))
      (by positivity)

end GsqgSingular.BareTangent
