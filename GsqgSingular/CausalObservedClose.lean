/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedChoice
public import GsqgSingular.CausalObservedTrial
public import GsqgSingular.CausalObservedTime
public import GsqgSingular.RecoveryEnergyTests
public import GsqgSingular.RecoveryEnergyFirst

@[expose] public section

/-!
# Recovery from the bootstrap tests

The measured gradient equals the frame matrix on every physical prefix
that passes the jet, plateau and square tests. Smoothness and the time
derivative bound include both one-sided endpoints. The first strip
uses the exact comparison theorem. No test of the measured gradient
is included in the bootstrap assumptions.
-/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.Causal.Observed

open Scales FrameChain FiniteHistory PV PV.Convolution
open TrialUpdate (Trials Entry phased agrees rowLengths)

variable {α b P m A first D : ℝ}

theorem first_width (ha : 1 < α) (hf : 0 < first) (hf' : first ≤ 1)
    (h : L b 0 ^ (-P) ≤ first^α) : L b 0 ^ (-P) ≤ first := by
  apply h.trans
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hf hf' ha.le

/-- A test of the model alone, in the moving coordinates. -/
def LaterProfile (α b A : ℝ) (i : ℕ) (G : MovingFrame.Mat) (W : Field) : Prop :=
  ContDiff ℝ 1 W ∧ (∀ z, W z ∈ Icc 0 1) ∧ (∀ z, radius z ≤ 1/2 → W z = 1) ∧
  (∀ z, ‖fderiv ℝ W z‖ ≤ A) ∧
  G = fderiv ℝ (squareVelocity α (cutoff α b i) (ContinuousLinearMap.id ℝ Point) W) 0

/-- Both constants, the rate K and the threshold for b, are independent
of the truncation index, the auxiliary clock and the trial. -/
theorem projected_fixed_point (ha : 1 < α) (hu : α < 2) (hm : 1 ≤ m) (hD : 0 ≤ D) (hA : 1 ≤ A)
    (d : WaveBounds) (C P c₀ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ b : ℝ in atTop, ∀ {Ω : ℕ → Schauder.Window} {c first τ S β : ℝ}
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
      let q := strip ha hu.le B (T_pos b) n x
      let M := matrix ha hu.le B (T_pos b) n x
      ∀ (W₁ P₁ : Path) (W : ℕ → Path), RecoveryEnergy.Seed ha hu B S β n x W₁ P₁ →
      RecoveryEnergy.Bounds ha hu B S D m n x y W →
      EqOn ((o 0).wave x).A (fun t =>
        fderiv ℝ (Synthesis.velocity α (first^α • W₁ t)) 0) (Icc 0 S) →
      (∀ t ∈ Icc 0 S, ∀ z, first * ‖fderiv ℝ (W₁ t) z‖ ≤ 2*A) →
      (∀ i < n, ∀ t ∈ Icc 0 S, LaterProfile α b A i (((o (i+1)).wave x).A t) (W i t)) →
      (∀ i ≤ n, ∀ t ∈ Icc 0 S, ∀ z, radius z ≤ RecoveryEnergy.span y first t i / 2 → q i t z = 1) →
      ∀ i ≤ n, EqOn (y i).M (M i) (Icc 0 S) ∧ ContDiffOn ℝ ∞ (M i) (Icc 0 S) ∧
        ∀ t ∈ Icc 0 S, HasDerivWithinAt (M i) (derivWithin (M i) (Icc 0 S) t) (Icc 0 S) t ∧
          ‖derivWithin (M i) (Icc 0 S) t‖ ≤ K * H b i ^ 2 := by
  obtain ⟨K,hK,h⟩ := fixed_point ha hu hm hD hA d C P c₀
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with b hb
  intro Ω c first τ S β n B x s r o hd hτ hτ' hc hl hf hf' hfa ho hx hS hp
    y q M W₁ P₁ W hseed hbounds hseedA hseedD hW hflat
  have hh := projected_properties ho x
  have he := hseed.exact hp hf hS
  have hj (i) (hi : i < n) (t) (ht : t ∈ Icc 0 S) := hbounds.1 t ht (i+1) hi
  have ht (i) (hi : i < n) (t) (ht : t ∈ Icc 0 S) :
      ∃ V : Field, LaterTest α b m A (RecoveryEnergy.span y first t (i+1)) i
        (y i) ((o (i+1)).wave x) t (q (i+1) t) V := by
    obtain ⟨hc,hv,hz,hg,ha'⟩ := hW i hi t ht
    exact ⟨W i t,hc,hv,hz,hg,hbounds.2 i hi t ht,ha'⟩
  have hr := hb B x o hd hτ hτ' hc hl (first_width ha hf hf' hfa) ⟨hp.2.positive.le,hS⟩ ho hx
    hh.1.2 (fun i hi => (hh.2 i hi).2) W₁ he hseedA hseedD hflat hj ht
  intro i hi
  exact ⟨(hr i hi).1,matrix_smooth hp hS i,physical_rate hp hS i (hr i hi).2⟩

end GsqgSingular.Causal.Observed
