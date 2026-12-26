/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileSelected

@[expose] public section

/-!
# Common initial bounds at every derivative order

The ratio of the initial spatial bound to the carrier scale is
uniform in the scale. The majorant depends on the derivative order
but the lower threshold does not.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace GsqgSingular.FirstGraph
open FirstProfile PacketBudget
open Carrier.Lift (startCost)

theorem initial_rate {L U f : ℝ} (α : ℝ) (d : coefficientData) (q m : ℕ) (K : ℕ → ℝ)
    (hL : 1 ≤ L) (hf : 0 < f) (hu : f ≤ U) :
    selectedTrace α f U L 5 q d K m ≤
      tracePrice U (startCost U q d) K m * FirstStretch.freq L := by
  have hpos := zero_lt_one.trans_le hL
  have h₀ : 0 < FirstStretch.freq L := FirstProfile.freq_pos hpos
  have hb : L^(-ballPower α 5) ≤ FirstStretch.freq L := by
    rw [← first_freq hpos]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith only [ballPower_ge α 5])
  have hb' := Real.rpow_pos_of_pos hpos (-ballPower α 5)
  unfold selectedTrace tracePrice carrierTrace correctionTrace
  rw [first_freq hpos,abs_mul,abs_mul,abs_of_pos h₀,abs_of_pos hb',mul_assoc,add_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (add_le_add_right hu 1) (by norm_num)) _)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (abs_nonneg _)))
    (by positivity) (by have := hf.trans_le hu; positivity)

end GsqgSingular.FirstGraph
