/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyResidual
public import GsqgSingular.PacketBudgetLattice

@[expose] public section

/-!
# Exponent margins for the true residual and the moving edge

All estimates use the actual radii R₊ and R_out and the loss K ≤ Q⁴.
The pointwise estimate leaves a margin for summing jets and integrating
over the full strip of width 2 R_b.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace GsqgSingular.EarlyEnergy
open GlobalEnergy (Word jet)
open StripTimes PacketBudget
open EarlyKernel (cost)

variable {α l M R D L : ℝ} {m : ℕ} {f : Field}

def edgeRadius (α l : ℝ) := radius α 60 l / (100*l^2)

def errorFactor (α D L : ℝ) (m : ℕ) :=
  2 * (2^m * ((1 + 4*cost α + 2^m*((1+L) * (2*cost α)))*(D+1)))

theorem Input.residual_cost {a : Input} (ha : 1 < a.α) (hM : 0 ≤ a.M)
    (_hν : 0 ≤ a.ν) (hu : a.ν ≤ 1) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hC : errorFactor a.α D L m ≤ exp (1000*a.M)) :
    a.residualCost m D L ≤ exp (-49000*a.M) := by
  have hc := EarlyKernel.cost_pos ha
  have h₁ : exp (-100000*a.M) ≤ exp (-50000*a.M) :=
    exp_le_exp.mpr (by linarith)
  have h₂ : exp (-90000*a.M) ≤ exp (-50000*a.M) :=
    exp_le_exp.mpr (by linarith)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hC (exp_pos (-50000*a.M)).le).trans_eq ?_)
  · unfold residualCost defectCost errorFactor
    have h :
        2 * (2^m * ((exp (-50000*a.M) +
          1 * (4 * cost a.α * exp (-50000*a.M)) +
          1 * (2^m * ((1+L) * (cost a.α * (2*exp (-50000*a.M)))))) * (D+1))) =
        errorFactor a.α D L m * exp (-50000*a.M) := by unfold errorFactor; ring
    refine le_trans ?_ h.le
    gcongr
  · rw [← exp_add]
    congr 1
    ring

theorem strip_margin (hf : StripBound m R (exp (-49000*M)) f)
    (hM : 1 ≤ M) (hR : R ≤ exp M) (hm : 8*modes m ≤ exp M) :
    (∀ w : Word, w.length ≤ m → ∀ x ∈ strip R, |jet 1 w f x| ≤ exp (-49000*M)) ∧
    modes m * exp (-49000*M) + localSobolev m R f ≤ exp (-250*M) := by
  refine ⟨fun w hw x hx => (hf.point x hx).bound w hw, ?_⟩
  have hn := modes_nonneg m
  have hs : modes m ≤ exp M := by linarith
  have hp := hf.width
  have h₁ := mul_le_mul_of_nonneg_right hs (exp_pos (-49000*M)).le
  rw [← exp_add, show M + -49000*M = -48999*M by ring] at h₁
  have h₂ : localSobolev m R f ≤ exp (-48999*M) := by
    refine hf.sobolev_le.trans (Real.sqrt_le_iff.mpr ⟨(exp_pos _).le, ?_⟩)
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul hm hR hp (exp_pos _).le)
      (sq_nonneg (exp (-49000*M)))
    rw [show modes m * (8*R*exp (-49000*M)^2) =
      8*modes m*R*exp (-49000*M)^2 by ring]
    refine hh.trans_eq ?_
    rw [sq, sq, ← exp_add, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    ring
  refine (add_le_add h₁ h₂).trans ?_
  rw [← two_mul]
  have he : 2 ≤ exp (48749*M) :=
    (show 2 ≤ 48749*M+1 by linarith).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem phase_margin {Q d P : ℝ} (hQ : 1 ≤ Q) (hM : 1 ≤ M)
    (hd : 0 < d) (hp : d ≤ P) (hr : 1000000*(Q^4*M*P) ≤ R) :
    100000*M ≤ (R-2*d)/Q^4/d - (4*P)/d - 1 := by
  have h₄ := one_le_pow₀ hQ (n := 4)
  have hq := zero_lt_one.trans_le hQ
  have hP := hd.le.trans hp
  have h₁ : Q^4*P ≤ Q^4*M*P :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hM) hP
  have h₂ : Q^4*d ≤ Q^4*M*P :=
    (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ Q^4)).trans h₁
  have h₃ : d ≤ Q^4*M*P := (le_mul_of_one_le_left hd.le h₄).trans h₂
  have h₅ : Q^4*M*d ≤ Q^4*M*P :=
    mul_le_mul_of_nonneg_left hp (by positivity)
  have hn : 0 ≤ Q^4*M*P := hd.le.trans h₃
  field_simp
  linarith only [h₁,h₂,h₃,h₅,hr,hn]

/-- The large radius gap more than pays for scaling by the backward
clock and for the moving cutoff R₀ = R_out/(100l²). -/
theorem phase_budget {C : ℝ} (ha : 1 < α) (hC : 1 ≤ C) :
    ∀ᶠ l : ℝ in atTop,
      100000*mass C l ≤
        (edgeRadius α l - 2*radius α 20 l)/(q l)^4/radius α 20 l -
          (4*radius α 40 l)/radius α 20 l - 1 := by
  filter_upwards [eventually_gt_atTop 0, power_absorbed 1 2 zero_lt_one,
    radius_gap ha (by norm_num : (0:ℝ)<20) (by norm_num : (20:ℝ)<40)
      zero_lt_one 0,
    radius_gap ha (by norm_num : (0:ℝ)<40) (by norm_num : (40:ℝ)<60)
      (by norm_num : (0:ℝ)<1/100000000) (5+C)] with l hl hg hd hR
  rw [one_mul, Real.rpow_two, Real.rpow_one] at hg
  rw [Real.rpow_zero, one_mul, one_mul] at hd
  have hq := q_pos l
  refine phase_margin (q_ge_one _) (mass_ge (zero_le_one.trans hC) _) (radius_pos _ _ _) hd ?_
  rw [edgeRadius, le_div_iff₀ (by positivity)]
  have hm := mass_pos C l
  have hp := radius_pos α 40 l
  have hh := mul_le_mul_of_nonneg_left hg
    (by positivity : 0 ≤ 100000000*((q l)^4*mass C l*radius α 40 l))
  rw [Real.rpow_add hq, show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,
    Real.rpow_natCast] at hR
  unfold mass at *
  linarith only [hh,hR]

theorem error_budget {C : ℝ} (hC : 1 ≤ C) (α D L : ℝ) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, errorFactor α D L m ≤ exp (1000*mass C l) ∧
      boxSize α l ≤ exp (mass C l) ∧ 8*modes m ≤ exp (mass C l) := by
  have hM := tendsto_mass (zero_lt_one.trans_le hC)
  filter_upwards [box_growth zero_lt_one α, power_absorbed 1 1 zero_lt_one,
    hM.eventually_ge_atTop (errorFactor α D L m), hM.eventually_ge_atTop (8*modes m)]
    with l hB hq hcost hm
  rw [one_mul] at hB
  rw [one_mul, Real.rpow_one, Real.rpow_one] at hq
  have hbound : l ≤ mass C l :=
    hq.trans (Real.self_le_rpow_of_one_le (q_ge_one _) hC)
  have hp := mass_pos C l
  exact ⟨hcost.trans (le_trans (by linarith) (Real.add_one_le_exp _)),
    hB.trans (exp_le_exp.mpr hbound),
    hm.trans (le_trans (by linarith) (Real.add_one_le_exp _))⟩

end GsqgSingular.EarlyEnergy
