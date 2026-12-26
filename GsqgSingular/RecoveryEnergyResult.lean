/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyMotion
public import GsqgSingular.TrialRecover

@[expose] public section

/-!
# Strict plateau recovery on a physical prefix

The scale threshold is uniform in the truncation and the prefix length.
Only the transported seed and the prescribed packet require model inputs.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate


namespace Geometry

theorem enlargement_eventually {α c m D : ℝ} (hα : 1 < α) (hu : α < 2)
    (hc : 0 < c) (hm : 1 ≤ m) (hD : 0 ≤ D) (C C' P : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {first S c' c'' C'' τ β : ℝ} {n : ℕ} {Ω : ℕ → Window}
      (B : ℝ) (z : Trials Ω α b first c C) (y : ℕ → Stage b) (W : ℕ → Path) (W₁ P₁ : Path),
      0 < first → first ≤ 1 → L b 0 ^ (-P) ≤ first ^ α →
      ∀ (hS : S ≤ T b) (hp : physical hα hu n B z S),
      Growth b c' C' n (lengths y) → Matched n z y → 4*C'' ≤ b →
      (∀ i < n, (y i).admissible c'' C'' τ i) →
      (∀ i < n, EqOn (y i).M (Causal.Observed.matrix hα hu.le B (T_pos b) n z i) (Icc 0 S)) →
      Seed hα hu B S β n z W₁ P₁ → (∀ x : Point, |x.2| < 11/20 * first → W₁ S x = 1) →
      (∀ i < n, Motion z y i (W i) S) →
      Plateaus hα hu B S n z y → Bounds hα hu B S D m n z y W →
      Margins hα hu B S D m n z y W → Enlarged hα hu B n z y ⟨S,hp.2.positive.le,hS⟩ := by
  filter_upwards [eventually_ge_atTop (800:ℝ),eventually_ge_atTop (8*kernelMass α),
    cutoff_room hα hu,cutoff_horizon hα hu,outer_small hα hu,tiny_young hα hu hc hD C C' P,
    TrialWidths.eventually_realized hα hu hc C C' P] with b hb hk hroom hcost ho hy hr
  intro first S c' c'' C'' τ β n Ω B z y W W₁ P₁ hf hf' hfloor hS hp hg ha hC had hM
    hseed hflat hmotion hpl hbounds hmarg
  apply enlarged_from_budgets hp hS hf hg hseed hflat
  intro i hi
  have hreal : ∀ t ∈ Icc 0 S,
      OldField.Realized α (localWidth α b i) (localCut α b i) (outerRadius α b i)
        (TrialYoung.outer hα hu B n i (localCut α b i) z (y i) t) := by
    intro t ht
    exact hr first hf hfloor Ω z B n y hg ha i (Nat.le_of_lt hi)
      ⟨t,Icc_subset_Icc_right hS ht⟩ (fun j hj =>
        TrialYoung.fixed_square hpl hf hf' (by linarith) hS ht (hj.trans (Nat.le_of_lt hi)))
      (hM i hi ht)
  have hpt := packet_test (by linarith) hC hS (had i hi) ho hreal (hmotion i hi)
  exact hpt.budget hb hk hm hf hp hS hg ha hi (hroom i) (hcost i)
    (hy B z y hf hfloor hg hS ha hbounds.1 i hi) (hmarg.2 i hi)

end Geometry

end GsqgSingular.RecoveryEnergy

