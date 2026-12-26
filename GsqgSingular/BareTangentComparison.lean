/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentApplied
public import GsqgSingular.BareTangentDivision

@[expose] public section

/-!
# Physical comparison for a recovered bare profile

The seven derivatives of the interior error and the two material
derivatives are explicit inputs. The support distance, exact plateau,
regularity, initial error transfer and exterior residual are conclusions.
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.BareTangent

open Scales FrameChain LayerScale
open Causal.Observed (matrix)
open RecoveryEnergy (Divided span region Matched Plateaus Nested outerVelocity stretch Comparison)
open BareGlue (Track frameRadius Confined division division_regular subtract_rate
  bare_track bare_periodic family_spatial JetBound PlaneBound separatedYoung accurate wind paste)
open UniformDecay (time)
open GlobalEnergy (shifted SupBound factor)

variable {α b first B c C c' C' S K k : ℝ} {φ : ℝ → ℝ} {m n i N : ℕ}
    {Ω : ℕ → Schauder.Window} {z : TrialUpdate.Trials Ω α b first c C} {y : ℕ → Stage b}
    {ha : 1 < α} {hu : α < 2} {hi : i ≤ n} {h₀ : 0 < S} {hS : S ≤ T b}
    {τ ℓ : ℕ → ℝ} {W Wb : Path}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem recoveredEstimate.comparison (h : recoveredEstimate ha hu φ m B n z y hi h₀ hS)
    (hphys : FiniteHistory.physical ha hu n B z S)
    (hf : 0 < first) (hf' : first ≤ 1) (hb : 40 ≤ b)
    (hr : ∀ j, Q b (j+1) + 1/4 ≤ GlobalEnergy.testRadius α b j)
    (hj : i+1 ≤ n) (hg : Growth b c' C' n (lengths y)) (heq : Matched n z y)
    (hwidth : ∀ s ∈ Icc 0 S, ∀ j < i+1, span y first s (i+1) ≤ span y first s j / 4)
    (hplateau : Plateaus ha hu B S n z y) (hnested : Nested ha hu B S n z y)
    (hM : EqOn (y i).M (matrix ha hu.le B (T_pos b) n z i) (Icc 0 S))
    (htime : Divided N S τ ℓ)
    (hm : 2 ≤ m) (hK : 493 ≤ K) (hK' : K ≤ Q b (i+1))
    (hconf : ∀ s ∈ Icc 0 S, Confined (frameRadius α b i) (W s - Wb s))
    (hv : ∀ s ∈ Icc 0 S, ContDiff ℝ (8:ℕ) (W s - Wb s) ∧
      PlaneBound 8 (W s - Wb s) (Q b (i+1)^K))
    (hp : ∀ s ∈ Icc 0 S, ∀ x : Point, ‖x‖ ≤ 3*frameRadius α b i → |x.2| ≤ 1/2 →
      Wb s x = 1 ∧ W s x = 1)
    (hjets : ∀ s ∈ Icc 0 S,
      JetBound (3*frameRadius α b i) 7
        ((barePath ha hu φ m B n z y hi h₀ hS s ∘ (y i).F.A (w b i) s) - Wb s)
        (Real.exp (-400 * Q b (i+1)^m)))
    (hy : separatedYoung α b i S (y i).F (TrialYoung.younger ha hu.le B n z (i+1))
      (prepared ha hu B n z (y i) i) K)
    (hcost : EarlyKernel.cost α ≤ Real.exp (Q b (i+1)^m))
    (hW : ∀ l < N+1, Track (ℓ l) 6 (shifted (τ l) W) (time (ℓ l) (shifted (τ l) W)))
    (hWb : Track S 6 Wb (time S Wb))
    (hW' : ∀ l < N+1, ∀ t ∈ Icc 0 (ℓ l),
      let s := t + τ l
      accurate α (Causal.Observed.cutoff α b i)
        (factor α (Schauder.amplitude z (i+1)) (span y first s (i+1)))
        (frameRadius α b i) (Q b (i+1)^m)
        (wind (y i).F (w b i) (outerVelocity ha hu B n z y i) s +
          prepared ha hu B n z (y i) i s)
        (W s) (time (ℓ l) (shifted (τ l) W) t))
    (hWb' : ∀ s ∈ Icc 0 S,
      accurate α (Causal.Observed.cutoff α b i)
        (factor α (Schauder.amplitude z (i+1)) (span y first s (i+1)))
        (frameRadius α b i) (Q b (i+1)^m)
        (wind (y i).F (w b i) (outerVelocity ha hu B n z y i) s)
        (Wb s) (time S Wb s))
    (hzero : SupBound (w b i) 8
      (paste (w b i) (1,0)
        (seed φ (w b i) (OldFlow.bareRadius α (L b i) (Q b (i+1)))) ((W-Wb) 0) -
        (Schauder.profile z (i+1)).val) (Real.exp (-90 * Q b (i+1)^m)))
    (hzeroW : ∀ s ∈ Icc 0 S, ∀ x ∈ TrialGap.test, W s x = 0)
    (hstretch : ∀ s ∈ Icc 0 S, |stretch y i s| ≤ k * H b (i+1)) :
    Comparison ha hu B S k m (K+1) n z y i W
      (division ha hu B n z y i N τ ℓ (barePath ha hu φ m B n z y hi h₀ hS) (W-Wb)) := by
  have hreg := h.regular htime hM hconf hW hWb
  have hgeom := h.geometry htime hconf hp
  have hbare := h.matched heq hj
  let P := barePath ha hu φ m B n z y hi h₀ hS
  have hres := BareGlue.division_residual (hα := ha) (hu := hu)
    (z := z) (y := y) (i := i) (P := P) (W := W) (Wb := Wb)
    htime hS hb hm hK hK'
    (matrix_regular (hu := hu) hS hM) (outer_family ha hu B n z y hi hS) hbare
    hconf h.small hv (h.flat hp) hjets hy hcost (matched_rate ha hu hf hg heq hS hj)
    hW hWb hW' hWb' hreg
  have hbnd := BareGlue.division_bounds_of_residual (hα := ha) (hu := hu)
    (z := z) (y := y) (i := i) (P := P) (V := W-Wb)
    htime hS hb hm hK hbare hconf h.small hv hzero hres
  exact RecoveryEnergy.comparison_of_glued
    (P := division ha hu B n z y i N τ ℓ P (W-Wb)) (m := m) (β := K+1)
    hphys hS hf hf' hb hr hj hwidth
    hplateau hnested hreg rfl
    (fun l hl t ht => (hgeom l hl t ht).1) (fun l hl t ht => (hgeom l hl t ht).2)
    BareGlue.division_gluedEquation hbnd
    (BareGlue.bare_glue (P := P) (k := m) htime hS hconf h.small hjets)
    (division_spatial htime hW) hzeroW hstretch

end GsqgSingular.BareTangent
