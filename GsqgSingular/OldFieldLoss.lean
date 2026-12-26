/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldCosts

@[expose] public section

/-!
# Accounting for the velocity loss across the observation window

No powers of the horizontal radius multiply the local graph error.
All other costs are paid before dividing by the current rate.
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.OldField
open Scales
open Causal.Observed (accuracy cutoff comparison comparison_pos cutoff_pos)

variable {α b q R X Y a m A B C D H J μ δ ρ η ε t v r ξ x : ℝ} {p i : ℕ}

theorem reserve_room (hq : 16 ≤ q) (hR : 1 ≤ R) (hρ : 0 < ρ)
    (hd : δ/ρ ≤ reserve q R) : 4*δ*R ≤ ρ/4 := by
  have hq₁ : 1 ≤ q := by linarith
  have hq₀ := zero_lt_one.trans_le hq₁
  have hr := zero_lt_one.trans_le hR
  have hh : reserve q R ≤ 1/(16*R) := by
    unfold reserve
    refine div_le_div₀ zero_le_one (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq₁))
      (by positivity) ?_
    exact mul_le_mul (hq.trans (le_mul_of_one_le_right hq₀.le (one_le_pow₀ hq₁)))
      (le_self_pow₀ hR (by decide)) hr.le (by positivity)
  have hp := (div_le_div_iff₀ hρ (by positivity : 0 < 16*R)).mp (hd.trans hh)
  linarith only [hp]

def lossFactor (A B C D Y : ℝ) := 8+8*A+8*B+4*(2*C+D*(2+Y))

theorem reserve_loss (hq : 1 ≤ q) (hR : 1 ≤ R)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hY : 0 ≤ Y) (hr : |r| ≤ 1) (_hξ : 0 ≤ ξ)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hμ : 0 ≤ μ)
    (hH' : H ≤ 8*q^5) (hJ' : J ≤ 8*q^5) (hμ' : μ ≤ 4*q^5)
    (hη : η ≤ 2*reserve q R) (ha : a ≤ reserve q R)
    (ht : t ≤ reserve q R) (hε : ε ≤ reserve q R)
    (hv : 0 ≤ v) (hv' : v ≤ reserve q R) (hx : 0 ≤ x) (hx' : x ≤ R)
    (hk : lossFactor A B C D Y ≤ q) :
    (4*η + A*H*R*a + B*J*t)*x + μ*(C*(ε+v)+D*((1+(1+|r| * Y))*v+ξ)) ≤
      (q⁻¹)^510 + μ*D*ξ := by
  let Z := reserve q R
  have hq₀ := zero_lt_one.trans_le hq
  have hR₀ := zero_lt_one.trans_le hR
  have hZ : 0 < Z := reserve_pos hq₀ hR₀
  have hq₅ : 1 ≤ q^5 := one_le_pow₀ hq
  have hR₂ : R ≤ R^2 := le_self_pow₀ hR (by decide)
  have hR₁ : 1 ≤ R^2 := hR.trans hR₂
  have hloc : (1+(1+|r| * Y))*v ≤ (2+Y)*Z := by
    exact mul_le_mul (by linarith only [mul_le_of_le_one_left hY hr]) hv' hv (by positivity)
  have hfield : 4*η + A*H*R*a + B*J*t ≤
      4*(2*Z)+A*(8*q^5)*R*Z+B*(8*q^5)*Z := by
    change η ≤ 2*Z at hη
    change a ≤ Z at ha
    change t ≤ Z at ht
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left hη (by norm_num)) ?_) ?_
    · exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hH' hA) hR₀.le) hZ.le)
    · exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ' hB) hZ.le)
  have hlocal : C*(ε+v)+D*((1+(1+|r| * Y))*v+ξ) ≤ C*(Z+Z)+D*((2+Y)*Z+ξ) := by
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hε hv') hC)
      (mul_le_mul_of_nonneg_left (add_le_add hloc le_rfl) hD)
  have he : (4*(2*Z)+A*(8*q^5)*R*Z+B*(8*q^5)*Z)*R +
      μ*(C*(Z+Z)+D*((2+Y)*Z+ξ)) ≤ lossFactor A B C D Y*(q^5*R^2*Z) + μ*D*ξ := by
    have h₁ := mul_le_mul_of_nonneg_right
      (hR₂.trans (le_mul_of_one_le_left (sq_nonneg _) hq₅)) hZ.le
    have h₂ := mul_le_mul_of_nonneg_left hR₂ (by positivity : 0 ≤ B*q^5*Z)
    have h₃ := mul_le_mul_of_nonneg_right
      (hμ'.trans (le_mul_of_one_le_right (by positivity) hR₁))
        (by positivity : 0 ≤ (2*C + D*(2+Y))*Z)
    unfold lossFactor
    linarith only [h₁,h₂,h₃]
  have hfinal : q*(q^5*R^2*Z) = (q⁻¹)^510 := by
    rw [← mul_assoc q _ Z, ← mul_assoc q,show Z = reserve q R from rfl,reserve,
      mul_div_cancel₀ _ (by positivity : q*q^5*R^2 ≠ 0)]
  exact (add_le_add (mul_le_mul hfield hx' hx (by positivity))
    (mul_le_mul_of_nonneg_left hlocal hμ)).trans
      (he.trans (add_le_add ((mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq hfinal) le_rfl))

end GsqgSingular.OldField
end
