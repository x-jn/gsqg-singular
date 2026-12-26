/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepUniform
public import GsqgSingular.WeightedStepTraceLine
public import GsqgSingular.WeightedStepMoments

@[expose] public section

/-!
# The uniform threshold survives spatial synthesis

The conclusion bounds genuine mixed derivatives of the initial
graph on both closed components. In particular both derivative
orders can be prescribed after the scale has been fixed.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales density)
open Horizontal.Capped (Grid)

variable {α ε R : ℝ} {φ : ℝ → ℝ}
    [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

set_option maxHeartbeats 1200000 in
theorem moving_uniform_moments (M : ℕ) (E : ℝ) :
    ∃ d : ℕ → ℕ, ∀ᶠ L : ℝ in atTop, ∀ m : ℕ, let Q := scaleQ L
      ∀ {s f S : ℝ} {lam B : ℝ → ℝ}, 0 < f → 0 < S →
      ∀ hT : TimeChange.Evolution s Q S f E lam B,
      ∀ {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)} {Y : ℝ → Graph (density φ)}
        {F : Family ε M s}
        (h : SelectedAt w σ (clockSchedule hT (scaleQ_pos L)) U Y L f S F),
        ∀ (G : Grid) (K : ℝ) (N : ℤ → Course ε M s),
        let X := latticePath G K F N (-(Q^2))
        let A := startCoeffs (projected G K F N)
        let u := fun j => h.lift m (G.freq j) ((labels G K).indicator N j)
        ∀ (a b c : ℕ) {P H : ℝ}, 0 < P → 0 ≤ H →

        let R := ∑' j, (1+|G.freq j|)^a * ‖u j‖
        (∀ j, w.embed m (u j) = w.embed M (A j)) ∧
        (∀ j, 7/2 < |G.freq j| → u j = 0) ∧
        (∀ x y, y ∈ domain ε → |partialSlice G A a m x y| ≤ R) ∧
        Summable (fun j => (1+|G.freq j|)^a * ‖u j‖) ∧
        R ≤ ((9/2)^a * (Q^(d m) * earlyWeight L Q H S b) * L^5) *
          ∑' j, movingMass w σ L P f Q S H b c (G.freq j) (X j) := by
  obtain ⟨d,hd⟩ := moving_uniform_trace w σ M E
  refine ⟨d,?_⟩
  filter_upwards [hd,eventually_ge_atTop 1] with L htr hL
  intro m Q s f S lam B hf hS hT U Y F h G K N X A u a b c P H hp hH Z
  have hs : -(Q^2) ≤ s := by linarith only [(neg_le_abs s).trans hT.length]
  have hstart : s < -S := by linarith only [hT.start,hS]
  have hs₀ := hstart.le.trans (neg_nonpos.mpr hS.le)
  have he (j : ℤ) : w.embed m (u j) = w.embed M (A j) := by
    unfold u A startCoeffs
    rw [h.embed_lift,projected_eq G K F N (h.map_sub hs₀)]
  have hcut (j : ℤ) (hj : 7/2 < |G.freq j|) : u j = 0 :=
    h.lift_high m _ _ hj
  have hA : CutAt G (7/2) A := lattice_high G K F N h.high

  refine ⟨he,hcut,fun x _ hy => hA.partial_le w he a le_rfl x hy,?_⟩
  have hL₀ := zero_lt_one.trans_le hL
  have hQ : 0 < Q := scaleQ_pos L
  have hω : 0 < earlyWeight L Q H S b := by unfold earlyWeight amplitude; positivity
  refine trace_sum (F := X) (ξ := G.freq) (a := a) (T := Q^(d m) * earlyWeight L Q H S b)
    (ι := energyMap w σ M) (ρ := movingRadius f P Q S) (v := movingV L Q H S b)
    (w := movingJ α L Q H S c) (t := fun j => ‖u j‖) hL (by positivity)
    (mass_summable w σ G K F N L P f Q S H b c)
    (fun j => moving_nonnegative w σ hL hQ hH P f S b c (G.freq j) (X j))
    (fun _ => norm_nonneg _) (fun j hj => by rw [hcut j hj,norm_zero]) ?_
  intro j _
  have ht : SmoothTrace w (Q^(d m)) m (A j) := by
    unfold A startCoeffs
    rw [projected_eq G K F N (h.map_sub hs₀)]
    exact htr m hS hT h.2.1 h.2.2.1 h.2.2.2 _ _
  obtain ⟨z,hz,hb⟩ := ht
  rw [w.embed_injective m (hz.trans (he j).symm)] at hb
  have h₀ := moving_start w σ hs hstart hL₀ hQ hS hf hp hH b (G.freq j) (projected G K F N j)
  exact hb.trans ((mul_le_mul_of_nonneg_left h₀ (pow_nonneg hQ.le (d m))).trans_eq
    (mul_assoc _ _ _).symm)

end GsqgSingular.WeightedStep

