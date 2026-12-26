module

public import GsqgSingular.PropagatorSourceInverse
public import GsqgSingular.PropagatorEquivalent

@[expose] public section

/-! # Completeness of the capped source norm

We keep the existing Banach space of analytic coefficient paths.
At fixed scales the least source cost defines an equivalent norm on it.
Both comparison constants are independent of the cap and lattice.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Horizontal Horizontal.VerticalJet Filter
open Capped (Grid)
open scoped Topology

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

variable {ε α L K P Q S f h s D : ℝ} {φ : ℝ → ℝ}

def sourceSeminorm (w : StripProfile α ε φ) (H : DiscardScale L P f Q S h s D)
    (hK : 0 ≤ K) (b c : ℕ) (G : Grid) (M : ℕ) :
    Seminorm ℂ (Capped.Space G (ENNReal.ofReal K) H.weights (domain ε) M) :=
  Seminorm.of (fun u => sourceNorm w K L P f Q S h D b c G (Capped.coeff u))
    (by
      intro u v
      rw [show Capped.coeff (u+v) = Capped.coeff u + Capped.coeff v from
        funext (Capped.coeff_add u v)]
      exact sourceNorm_add H (finite_source w H hK b c (Capped.finite_coeff u)).1
        (finite_source w H hK b c (Capped.finite_coeff v)).1)
    (by
      intro z u
      rw [show Capped.coeff (z • u) = z • Capped.coeff u from
        funext (Capped.coeff_smul z u)]
      exact sourceNorm_smul H (finite_source w H hK b c (Capped.finite_coeff u)).1 z)

variable (w : StripProfile α ε φ) (H : DiscardScale L P f Q S h s D) (hK : 0 ≤ K)
    (b c : ℕ) (G : Grid) (M : ℕ)

theorem sourceSeminorm_upper (u : Capped.Space G (ENNReal.ofReal K) H.weights (domain ε) M) :
    sourceSeminorm w H hK b c G M u ≤ sourceCost M L P S h D * ‖u‖ := by
  have hu := finite_source w H hK b c (Capped.finite_coeff u)
  have he := hu.2
  rw [Capped.Finite.norm,(Capped.hasSum_weight u).tsum_eq] at he
  exact he

theorem sourceSeminorm_lower (u : Capped.Space G (ENNReal.ofReal K) H.weights (domain ε) M) :
    ‖u‖ ≤ Q^(discardPower α M b c) * sourceSeminorm w H hK b c G M u := by
  have hu := (finite_source w H hK b c (Capped.finite_coeff u)).1
  have he := (sourceNorm_finite H hK hu).2
  rw [(Capped.hasSum_weight u).tsum_eq] at he
  exact he

theorem sourceSeminorm_comparison :
    NormComparison (sourceSeminorm w H hK b c G M) (Q^(discardPower α M b c))
      (sourceCost M L P S h D) :=
  ⟨pow_pos (zero_lt_one.trans_le (one_le_two.trans H.scale)) _,sourceCost_nonneg H M,
    sourceSeminorm_lower w H hK b c G M,sourceSeminorm_upper w H hK b c G M⟩

theorem sourceSeminorm_eq_zero (u : Capped.Space G (ENNReal.ofReal K) H.weights (domain ε) M) :
    sourceSeminorm w H hK b c G M u = 0 ↔ u = 0 :=
  (sourceSeminorm_comparison w H hK b c G M).eq_zero u

theorem sourceSeminorm_lipschitz :
    LipschitzWith ⟨sourceCost M L P S h D,sourceCost_nonneg H M⟩
      (sourceSeminorm w H hK b c G M) :=
  (sourceSeminorm_comparison w H hK b c G M).lipschitz

theorem sourceSeminorm_complete
    (u : ℕ → Capped.Space G (ENNReal.ofReal K) H.weights (domain ε) M)
    (hu : ∀ δ > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, sourceSeminorm w H hK b c G M (u m - u n) < δ) :
    ∃ v, Tendsto (fun n => sourceSeminorm w H hK b c G M (u n - v)) atTop (𝓝 0) :=
  (sourceSeminorm_comparison w H hK b c G M).complete u hu

end GsqgSingular.Propagator
