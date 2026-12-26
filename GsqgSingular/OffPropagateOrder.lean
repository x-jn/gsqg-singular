/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.FlowH3
public import GsqgSingular.VariableRate

@[expose] public section

/-! # A real Sobolev order controlling the Wiener seminorm -/

noncomputable section
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.OffCenter.Order

open Galerkin LogTriad UniformDecay

variable {α β μ s : ℝ} {f : Field} {a : Coeff}

/-- Squared Sobolev norm in the angular torus convention. -/
def square (s : ℝ) (f : Field) : ℝ :=
  ∑' k, (1 + freq k ^ 2) ^ s * ‖fourier f k‖ ^ 2

theorem square_summable (hs : s ≤ 5) (hf : SmoothPeriodic f) :
    Summable (fun k => (1 + freq k ^ 2) ^ s * ‖fourier f k‖ ^ 2) := by
  refine (Wiener.summable_hs hf 5).of_nonneg_of_le (fun _ => by positivity) ?_
  intro k
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [hsWeight,← Real.rpow_natCast (1 + freq k ^ 2) 5]
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _))
    (by simpa only [Nat.cast_ofNat] using hs)

theorem square_nonneg (s : ℝ) (f : Field) : 0 ≤ square s f :=
  tsum_nonneg (fun _ => by positivity)

theorem square_nat (m : ℕ) (f : Field) : square m f = hsEnergy m (fourier f) := by
  simp only [square,hsEnergy,Real.rpow_natCast,hsWeight]

theorem weight_eq (s : ℝ) (k : Mode) :
    wt s k = Real.exp s * (1 + freq k ^ 2) ^ s := by
  rw [wt,factor,mul_add,mul_one,Real.exp_add,
    Real.rpow_def_of_pos (by positivity),mul_comm s]

theorem energy_eq (s : ℝ) (f : Field) :
    LogRate.energy s (fourier f) = Real.exp s * square s f := by
  rw [LogRate.energy,square,← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [weight_eq,mul_assoc]

/-- β can be chosen uniformly for a range of α. The sum is finite
in the strict range μ > 1 + β used here. -/
def embedding (β μ : ℝ) : ℝ := Wiener.embedding3 (β + 3 - μ)

theorem embedding_summable (hμ : 1 + β < μ) :
    Summable (fun k : Mode => (1 + freq k ^ 2) ^ (β - μ)) := by
  have he : β + 3 - μ - 3 = β - μ := by ring
  simpa only [he] using Wiener.summable_h3_factor (α := β + 3 - μ) (by linarith only [hμ])

theorem embedding_eq (β μ : ℝ) :
    embedding β μ = Real.sqrt (∑' k : Mode, (1 + freq k ^ 2) ^ (β - μ)) := by
  simp only [embedding,Wiener.embedding3,show β + 3 - μ - 3 = β - μ by ring]

theorem embedding_nonneg (β μ : ℝ) : 0 ≤ embedding β μ := Wiener.embedding3_nonneg _

theorem embedding_pos (hμ : 1 + β < μ) : 0 < embedding β μ := by
  rw [embedding_eq]
  exact Real.sqrt_pos.mpr (Summable.tsum_pos (embedding_summable hμ)
    (fun _ => by positivity) 0 (by positivity))

/-- The factor exp(-μ) compensates the constant piece of the logarithmic
weight. -/
def scale (β μ : ℝ) := embedding β μ * Real.sqrt (Real.exp (-μ))

theorem scale_pos (hμ : 1 + β < μ) : 0 < scale β μ :=
  mul_pos (embedding_pos hμ) (Real.sqrt_pos.mpr (Real.exp_pos _))

private theorem frequency_le (ha : 1 < α) (hb : α ≤ β) (hs : μ ≤ s) (k : Mode) :
    freq k ^ α ≤ Real.sqrt ((1 + freq k ^ 2) ^ (β - μ)) *
      Real.sqrt (Real.exp (-μ) * wt s k) := by
  apply (sq_le_sq₀ (Wiener.power_nonneg _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (mul_nonneg (Real.exp_pos _).le (wt_pos _ _).le),
    ← Real.rpow_mul_natCast (freq_nonneg k),mul_comm α,
    Real.rpow_natCast_mul (freq_nonneg k)]
  calc
    _ ≤ (1 + freq k ^ 2) ^ α :=
      Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_left zero_le_one)
        (zero_lt_one.trans ha).le
    _ ≤ (1 + freq k ^ 2) ^ β :=
      Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) hb
    _ = (1 + freq k ^ 2) ^ (β - μ) * (Real.exp (-μ) * wt μ k) := by
      rw [weight_eq,← mul_assoc (Real.exp (-μ)),← Real.exp_add,neg_add_cancel,
        Real.exp_zero,one_mul,← Real.rpow_add (by positivity),sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (LogRate.order_mono hs k) (Real.exp_pos _).le) (by positivity)

theorem control_le (ha : 1 < α) (hu : α ≤ 2) (hb : α ≤ β) (hμ : 1 + β < μ)
    (hs : μ ≤ s) (hs₁ : s ≤ 5) (hm : Synthesis.Moments a) :
    control α a ≤ scale β μ * Real.sqrt (LogRate.energy s a) := by
  let b (k : Mode) := Real.sqrt ((1 + freq k ^ 2) ^ (β - μ))
  let d (k : Mode) := Real.sqrt (Real.exp (-μ) * wt s k) * ‖a k‖
  have h₁ (k : Mode) : b k ^ 2 = (1 + freq k ^ 2) ^ (β - μ) :=
    Real.sq_sqrt (by positivity)
  have h₂ (k : Mode) : d k ^ 2 = Real.exp (-μ) * (wt s k * ‖a k‖ ^ 2) := by
    unfold d
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (Real.exp_pos _).le (wt_pos _ _).le),mul_assoc]
  apply (Rate.summable_control ha hu hm).tsum_le_of_sum_le
  intro F
  have h₁' : Real.sqrt (∑ k ∈ F, b k ^ 2) ≤ embedding β μ := by
    simp_rw [h₁,embedding_eq]
    exact Real.sqrt_le_sqrt ((embedding_summable hμ).sum_le_tsum F (fun _ _ => by positivity))
  have h₂' : Real.sqrt (∑ k ∈ F, d k ^ 2) ≤
      Real.sqrt (Real.exp (-μ)) * Real.sqrt (LogRate.energy s a) := by
    simp_rw [h₂]
    rw [← Finset.mul_sum,← Real.sqrt_mul (Real.exp_pos _).le]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      ((LogRate.summable_energy hs₁ hm).sum_le_tsum F
        (fun k _ => mul_nonneg (wt_pos _ _).le (sq_nonneg _))) (Real.exp_pos _).le)
  calc
    _ ≤ ∑ k ∈ F, b k * d k := by
      refine Finset.sum_le_sum fun k _ => ?_
      unfold b d
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (frequency_le ha hb hs k) (norm_nonneg _)
    _ ≤ _ := by
      rw [scale,mul_assoc]
      exact (Real.sum_mul_le_sqrt_mul_sqrt F b d).trans
        (mul_le_mul h₁' h₂' (Real.sqrt_nonneg _) (embedding_nonneg _ _))

end GsqgSingular.OffCenter.Order
