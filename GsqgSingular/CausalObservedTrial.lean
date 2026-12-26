/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedMoving
public import GsqgSingular.TrialUpdate
public import GsqgSingular.GlobalEnergyPassive

@[expose] public section

/-!
# The matrix test on an actual finite fixed point

All derivative and discrepancy tests for later strips use normalized
packet coordinates. The first strip uses the physical scalar and its
actual frequency. Each test is local to the specified time prefix.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace GsqgSingular.Causal.Observed
open PV PV.Convolution MovingFrame FrameChain Scales FiniteHistory
open TrialUpdate (Trials Entry agrees phased rowLengths)
open LayerScale (width)

variable {α b c C c₀ τ A m β first S t : ℝ} {n i : ℕ} {d : WaveBounds}
  {Ω : ℕ → Schauder.Window}

theorem seed_eq (ha : 1 < α) (hu : α ≤ 2) (B : ℝ) (n : ℕ)
    (x : Trials Ω α b first c C) (hS : S ≤ T b)
    (he : Schauder.amplitude x 0 = first^α) {W : Path}
    (h : EqOn (strip ha hu B (T_pos b) n x 0) W (Icc 0 S)) :
    EqOn (fun t => fderiv ℝ (Synthesis.velocity α (first^α • W t)) 0)
      (matrix ha hu B (T_pos b) n x 0) (Icc 0 S) := by
  intro t ht
  have ht' : t ∈ Icc 0 (T b) := ⟨ht.1,ht.2.trans hS⟩
  have hq := strip_regular ha hu B (T_pos b) n x 0 ht'
  have hd := (Synthesis.velocity_smooth hu hq).differentiable (by simp) 0
  dsimp only
  rw [← h ht,GlobalEnergy.velocity_smul hu hq,fderiv_const_smul hd,
    matrix_sum ha hu B (T_pos b) n x 0 ht',Finset.sum_range_one,he]

theorem speed_eq (hfirst : 0 < first) (ht : t ∈ Icc 0 (T b))
    {o : ℕ → Entry (Trials Ω α b first c C) b} {x : Trials Ω α b first c C}
    (h : agrees n o x) (hi : i < n) :
    ((o i).y x).speed α i t = Schauder.amplitude x (i+1) *
      width b first (rowLengths o x) (i+1) t ^ (-α) := by
  rw [(h _ hi).2,LayerScale.clock (g := rowLengths o x) (i := i+1) α hfirst
    (fun j _ => ((o j).y x).F.positive _ (right_mem_Icc.mpr (T_pos b).le))
    (fun j _ => ((o j).y x).F.positive _ ht)]
  rfl

def LaterTest (α b m A δ : ℝ) (i : ℕ) (y : Stage b) (w : Wave) (t : ℝ)
    (q W : Field) : Prop :=
  ContDiff ℝ 1 W ∧ (∀ z, W z ∈ Icc 0 1) ∧ (∀ z, radius z ≤ 1/2 → W z = 1) ∧
  (∀ z, ‖fderiv ℝ W z‖ ≤ A) ∧
  Real.sqrt (∫ z in GlobalEnergy.box (GlobalEnergy.testRadius α b i),
    (q (TrialGap.axes (y.F.e t) δ z) - W z)^2) ≤ accuracy m b i ∧
  w.A t = fderiv ℝ (squareVelocity α (cutoff α b i) (ContinuousLinearMap.id ℝ Point) W) 0

/-- Recover the matrices by causality, without any assumption on the
profiles in the input windows apart from the defining trial constraints.
The plateau and norm hypotheses concern only the fixed point. -/
theorem fixed_point (ha : 1 < α) (hu : α < 2) (hm : 1 ≤ m) (hβ : 0 ≤ β) (hA : 1 ≤ A)
    (d : WaveBounds) (C P c₀ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ b : ℝ in atTop, ∀ {Ω : ℕ → Schauder.Window} {c first τ S : ℝ}
      {n : ℕ} (B : ℝ) (x : Trials Ω α b first c C)
      {s : Trials Ω α b first c C → Wave → SmoothStability.Smooth → Prop}
      {r : ℕ → Trials Ω α b first c C → Stage b → Wave → SmoothStability.Smooth → Prop}
      (o : ℕ → Entry (Trials Ω α b first c C) b),
      d.good → 0 ≤ τ → τ ≤ 1 → 0 < c₀ → laws d α b c C τ c₀ →
      L b 0 ^ (-P) ≤ first → S ∈ Icc 0 (T b) → phased Ω s r d α c C τ c₀ n o → agrees n o x →
      let q := strip ha hu.le B (T_pos b) n x
      let M := matrix ha hu.le B (T_pos b) n x
      let δ := width b first (rowLengths o x)
      Recovers (T b) (firstStart b τ) (tolerance b 0) (L b 0)
        (M 0) ((o 0).wave x).A ((o 0).wave x).R →
      (∀ i < n, Recovers (T b) (startTime b τ (i+1)) (tolerance b (i+1)) (rate b (i+1))
        (M (i+1)) (PredictionRate.predicted ((o i).y x).F
          (((o i).y x).speed α i) ((o (i+1)).wave x).A) ((o (i+1)).wave x).R) →
      ∀ W₁ : Path, EqOn (q 0) W₁ (Icc 0 S) →
      EqOn ((o 0).wave x).A (fun t =>
        fderiv ℝ (Synthesis.velocity α (first^α • W₁ t)) 0) (Icc 0 S) →
      (∀ t ∈ Icc 0 S, ∀ y, first * ‖fderiv ℝ (W₁ t) y‖ ≤ 2*A) →
      (∀ i ≤ n, ∀ t ∈ Icc 0 S, ∀ y, radius y ≤ δ i t / 2 → q i t y = 1) →
      (∀ i < n, ∀ t ∈ Icc 0 S, GlobalEnergy.SupBound (δ (i+1) t) 4
        (q (i+1) t) (Q b (i+1)^β)) →
      (∀ i < n, ∀ t ∈ Icc 0 S, ∃ W : Field, LaterTest α b m A (δ (i+1) t) i
        ((o i).y x) ((o (i+1)).wave x) t (q (i+1) t) W) →
      ∀ i ≤ n, EqOn ((o i).y x).M (M i) (Icc 0 S) ∧
        FirstStretch.Regular (M i) (Icc 0 S) (K * H b i ^ 2) := by
  obtain ⟨K,hK,h⟩ := recover_prefix ha hu hm hβ (by linarith only [hA] : 1 ≤ 2*A) d C P c₀
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with b hb
  intro Ω c first τ S n B x s r o hd hτ hτ' hc hl hf hS ho hx q M δ hr₀ hr W₁ hw he ha₁ hp hj ht
  have hpos := (Real.rpow_pos_of_pos (L_pos _ _) _).trans_le hf
  have ha₀ : Schauder.amplitude x 0 = first ^ α :=
    (hx 0 (Nat.zero_le _)).2.trans LayerScale.amplitude_zero
  have hseed := he.trans (seed_eq ha hu.le B n x hS.2 ha₀ hw)
  have hfirst (t) (ht : t ∈ Icc 0 S) (z : Point) :
      first * ‖fderiv ℝ (q 0 t) z‖ ≤ 2*A := by
    rw [hw ht]
    exact ha₁ t ht z
  refine hb B x o hd hτ hτ' hc hl hf hS ho (fun i hi => (hx i hi).2) hr₀ hr hseed
    hfirst hp hj ?_
  intro i hi t ht'
  obtain ⟨W,hW,hval,hz,hder,herr,hA'⟩ := ht i hi t ht'
  have ht'' : t ∈ Icc 0 (T b) := ⟨ht'.1,ht'.2.trans hS.2⟩
  have hδ : 0 < δ (i+1) t := (ho.growth_at hl x).width hpos hi ht''
  exact compares_of_moving ha hu hδ ht'' _ _
    (strip_regular ha hu.le B (T_pos b) n x _ ht'').1.continuous hW hval hz hder herr hA'
    (speed_eq hpos ht'' hx hi)

end GsqgSingular.Causal.Observed
