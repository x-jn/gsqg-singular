/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialRecover
public import GsqgSingular.CausalObservedClose

@[expose] public section

/-!
# Simultaneous agreement of the frame, cut and exterior observations

The model tests do not assume any equality of measured matrices.
-/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.TrialYoung

open Scales FrameChain FiniteHistory Causal.Observed
open TrialUpdate (Trials Entry phased agrees)
variable {α c m A D : ℝ}

theorem recover_both (ha : 1 < α) (hu : α < 2) (hm : 1 ≤ m) (hD : 0 ≤ D) (hA : 1 ≤ A)
    (hc : 0 < c) (d : WaveBounds) (C P c₀ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ b : ℝ in atTop, ∀ {Ω : ℕ → Schauder.Window} {first τ S β : ℝ}
      {n : ℕ} (B : ℝ) (x : Trials Ω α b first c C)
      {s : Trials Ω α b first c C → Wave → SmoothStability.Smooth → Prop}
      {r : ℕ → Trials Ω α b first c C → Stage b → Wave → SmoothStability.Smooth → Prop}
      (o : ℕ → Entry (Trials Ω α b first c C) b),
      d.good → 0 ≤ τ → τ ≤ 1 → 0 < c₀ → laws d α b c C τ c₀ →
      0 < first → first ≤ 1 → L b 0 ^ (-P) ≤ first^α →
      phased Ω (projectedSeed ha hu.le B n b τ s) (projectedStep ha hu.le B n τ r)
        d α c C τ c₀ n o → agrees n o x →
      S ≤ T b → FiniteHistory.physical ha hu n B x S →
      let y := fun i => (o i).y x
      let M := matrix ha hu.le B (T_pos b) n x
      ∀ (W₁ P₁ : Path) (W : ℕ → Path), RecoveryEnergy.Seed ha hu B S β n x W₁ P₁ →
      RecoveryEnergy.Bounds ha hu B S D m n x y W →
      EqOn ((o 0).wave x).A (fun t =>
        fderiv ℝ (Synthesis.velocity α (first^α • W₁ t)) 0) (Icc 0 S) →
      (∀ t ∈ Icc 0 S, ∀ z, first * ‖fderiv ℝ (W₁ t) z‖ ≤ 2*A) →
      (∀ i < n, ∀ t ∈ Icc 0 S, LaterProfile α b A i (((o (i+1)).wave x).A t) (W i t)) →
      RecoveryEnergy.Plateaus ha hu B S n x y → RecoveryEnergy.Nested ha hu B S n x y →
      Recovered ha hu B S n x y ∧
      (∀ t ∈ Icc 0 S, Synthesis.velocity α (initialData ha hu.le B n (1/16) x t) =
        Synthesis.velocity α (younger ha hu.le B n x 0 t)) ∧
      ∀ i ≤ n, EqOn (y i).M (M i) (Icc 0 S) ∧ ContDiffOn ℝ ∞ (M i) (Icc 0 S) ∧
        ∀ t ∈ Icc 0 S, HasDerivWithinAt (M i) (derivWithin (M i) (Icc 0 S) t) (Icc 0 S) t ∧
          ‖derivWithin (M i) (Icc 0 S) t‖ ≤ K * H b i ^ 2 := by
  obtain ⟨K,hK,h⟩ := projected_fixed_point ha hu hm hD hA d C P c₀
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop 40,h,
    recovered_eventually ha hu hc C (budget d c₀ C) P] with b hb h₁ h₂
  intro Ω first τ S β n B x s r o hd hτ hτ' hc₀ hl hf hf' hfa ho hx hS hp
    y M W₁ P₁ W hseed hbounds hseedA hseedD hW hflat hn
  have hh := h₁ B x o hd hτ hτ' hc₀ hl hf hf' hfa ho hx hS hp W₁ P₁ W
    hseed hbounds hseedA hseedD hW (hflat.ball hf hf' hb hS)
  refine ⟨?_,fun _ ht => (seed_cut hn ht).2,hh⟩
  exact h₂ first hf hf' hfa Ω x B n y (ho.growth_at hl x) (fun i hi => (hx i hi).2)
    ⟨hp.2.positive.le,hS⟩ hflat hn (fun i hi => (hh i hi.le).1)

end GsqgSingular.TrialYoung
