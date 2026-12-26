module

public import GsqgSingular.PropagatorSourceComparison
public import GsqgSingular.LateIterationSpace

@[expose] public section

/-! # Total order on a common interval at fixed finite cap

The common space in the nonlinear iteration carries the sum of the
ordinary uniform path bounds. A finite cap allows us to restore the
exponential on the entire lattice, with an explicit cost depending
on the fixed cap. This comparison is used only for continuity.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set Filter Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateIteration (uniform Common)
open scoped Topology

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

variable {ε α L K P Q S f h a D : ℝ} {φ : ℝ → ℝ} {M : ℕ} {G : Grid}
    (H : DiscardScale L P f Q S h a D)

theorem uniform_weight (k : ℝ) (N : C(Icc a 0,Jet (domain ε) M)) (t : Icc a 0) :
    A 1 k (N t) ≤ weight (uniform (Icc a 0)) 0 k N := by
  have he := (atFreq (uniform (Icc a 0)) 0 k).le_envelope k N t
  rw [factor_eq] at he
  change Real.exp (0 * height 0 k) / 1 * A 1 k (N t) ≤ _ at he
  rwa [zero_mul,Real.exp_zero,div_one,one_mul] at he

theorem uniform_weight_le (k : ℝ) (N : C(Icc a 0,Jet (domain ε) M)) :
    weight (uniform (Icc a 0)) 0 k N ≤ weight H.weights (ENNReal.ofReal K) k N := by
  refine Weights.envelope_le _ _ _ (weight_nonneg ..) ?_
  intro t
  rw [factor_eq]
  change Real.exp (0 * height 0 k) / 1 * A 1 k (N t) ≤ _
  rw [zero_mul,Real.exp_zero,div_one,one_mul]
  have he := (atFreq H.weights (ENNReal.ofReal K) k).le_envelope k N t
  rw [factor_eq] at he
  change Real.exp (H.weights.ρ t * height (ENNReal.ofReal K) k) / 1 * A 1 k (N t) ≤ _ at he
  rw [div_one] at he
  exact (le_mul_of_one_le_left (A_nonneg zero_le_one k (N t))
    (Real.one_le_exp (mul_nonneg (H.weights.ρ_nonneg t) (height_nonneg _ _)))).trans he

theorem common_weight_le (hK : 0 ≤ K) (k : ℝ) (N : C(Icc a 0,Jet (domain ε) M)) :
    weight H.weights (ENNReal.ofReal K) k N ≤
      Real.exp (baseRadius f P*K) * weight (uniform (Icc a 0)) 0 k N :=
  weight_upper H hK N (weight_nonneg ..) (uniform_weight k N)

theorem common_finite (hK : 0 ≤ K) (x : Common (Icc a 0) G (domain ε) M) :
    Capped.Finite G (ENNReal.ofReal K) H.weights (coeff x) :=
  Summable.of_nonneg_of_le (fun _ => weight_nonneg ..) (fun _ => common_weight_le H hK _ _)
    ((hasSum_weight x).summable.mul_left (Real.exp (baseRadius f P*K)))

theorem common_estimate (hK : 0 ≤ K) (x : Common (Icc a 0) G (domain ε) M) :
    ‖x‖ ≤ ‖(common_finite H hK x).toSpace‖ ∧
    ‖(common_finite H hK x).toSpace‖ ≤ Real.exp (baseRadius f P*K) * ‖x‖ := by
  rw [Capped.Finite.norm]
  have hx := Summable.hasSum (common_finite H hK x)
  exact ⟨hasSum_le (fun _ => uniform_weight_le H _ _) (hasSum_weight x) hx,
    hasSum_le (fun _ => common_weight_le H hK _ _) hx
      ((hasSum_weight x).mul_left (Real.exp (baseRadius f P*K)))⟩

variable {I : Type*} {p : Filter I}
    {X : I → Common (Icc a 0) G (domain ε) M} {x : Common (Icc a 0) G (domain ε) M}

theorem common_capped_zero (hK : 0 ≤ K) (hx : Tendsto X p (𝓝 x)) :
    Tendsto (fun i => ‖(common_finite H hK (x - X i)).toSpace‖) p (𝓝 0) := by
  have hu := (tendsto_iff_norm_sub_tendsto_zero.mp hx).const_mul (Real.exp (baseRadius f P*K))
  rw [mul_zero] at hu
  apply squeeze_zero (fun _ => norm_nonneg _) _ hu
  intro i
  exact (common_estimate H hK (x - X i)).2.trans_eq
    (congrArg (Real.exp (baseRadius f P*K) * ·) (norm_sub_rev x (X i)))

include H in
theorem common_tendsto_iff (w : StripProfile α ε φ) (hK : 0 ≤ K) (b c : ℕ) :
    Tendsto X p (𝓝 x) ↔
    Tendsto (fun i => sourceNorm w K L P f Q S h D b c G (coeff (x-X i))) p (𝓝 0) := by
  have hv (i : I) := finite_source w H hK b c (common_finite H hK (x-X i))
  constructor
  · intro hx
    have ht := (common_capped_zero H hK hx).const_mul (sourceCost M L P S h D)
    rw [mul_zero] at ht
    exact squeeze_zero (fun i => sourceNorm_nonneg H (hv i).1) (fun i => (hv i).2) ht
  intro hx
  have ht := hx.const_mul (Q^(discardPower α M b c))
  rw [mul_zero] at ht
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ ht)
  intro i
  rw [norm_sub_rev]
  have he := (common_estimate H hK (x-X i)).1
  rw [Capped.Finite.norm] at he
  exact he.trans (sourceNorm_finite H hK (hv i).1).2

end GsqgSingular.Propagator
