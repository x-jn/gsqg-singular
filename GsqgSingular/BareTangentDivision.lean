/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentReady
public import GsqgSingular.BareTangentMatched
public import GsqgSingular.BareGlueDivision
public import GsqgSingular.BareGlueOne
public import GsqgSingular.RecoveryEnergyPhysical

@[expose] public section

/-!
# Regularity and geometry for the actual piecewise comparison

The recovered exterior profile uses the same observation interval as
the clock. On each time slab the correction is the difference of the
two actual paths. No independent glued path is supplied as input.
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.BareTangent

open Scales FrameChain LayerScale
open Causal.Observed (matrix matrix_continuous)
open RecoveryEnergy (Divided span region)
open BareGlue (Track frameRadius Confined division division_regular subtract_rate
  bare_track bare_periodic family_spatial)
open UniformDecay (time)
open GlobalEnergy (shifted)

variable {α b first B c C S : ℝ} {φ : ℝ → ℝ} {m n i N : ℕ} {Ω : ℕ → Schauder.Window}
    {z : TrialUpdate.Trials Ω α b first c C} {y : ℕ → Stage b}
    {ha : 1 < α} {hu : α < 2} {hi : i ≤ n} {h₀ : 0 < S} {hS : S ≤ T b}
    {τ ℓ : ℕ → ℝ} {W Wb : Path}

set_option maxHeartbeats 650000 in
theorem matrix_time_regular {lo up : ℕ → ℝ} {T₀ : ℝ}
    (ha : 1 < α) (hu : α ≤ 2) (B : ℝ) (hp : 0 < T₀) (n : ℕ)
    (z : Schauder.Trials Ω lo up) (i : ℕ) :
    ContinuousOn (matrix ha hu B hp n z i) (Icc 0 T₀) := by
  have hc := matrix_continuous (W := Ω) (lo := lo) (hi := up) ha hu B hp n i
  have ht : Continuous (fun t : Icc 0 T₀ => (z,t)) :=
    continuous_const.prodMk continuous_id
  exact continuousOn_iff_continuous_domRestrict.mpr (hc.comp ht)

set_option maxHeartbeats 650000 in
theorem matrix_regular (hS : S ≤ T b)
    (hM : EqOn (y i).M (matrix ha hu.le B (T_pos b) n z i) (Icc 0 S)) :
    ContinuousOn (y i).M (Icc 0 S) :=
  ((matrix_time_regular ha hu.le B (T_pos b) n z i).mono
    (Icc_subset_Icc_right hS)).congr hM

theorem recoveredEstimate.regular (h : recoveredEstimate ha hu φ m B n z y hi h₀ hS)
    (htime : Divided N S τ ℓ)
    (hM : EqOn (y i).M (matrix ha hu.le B (T_pos b) n z i) (Icc 0 S))
    (hconf : ∀ s ∈ Icc 0 S, Confined (frameRadius α b i) (W s - Wb s))
    (hW : ∀ l < N+1, Track (ℓ l) 6 (shifted (τ l) W) (time (ℓ l) (shifted (τ l) W)))
    (hWb : Track S 6 Wb (time S Wb)) :
    (division ha hu B n z y i N τ ℓ (barePath ha hu φ m B n z y hi h₀ hS) (W-Wb)).regular S := by
  refine division_regular htime hS (matrix_regular (hu := hu) hS hM)
    (bare_track h.1 6) (fun _ ht => bare_periodic h.1 ht) hconf h.small ?_
    (family_spatial (outer_family ha hu B n z y hi hS) 6)
    (outer_regular ha hu B n z y hi h₀ hS).periodic
    (family_spatial (young_family ha hu B n z (i+1) hS) 7)
  intro l hl
  have hh := htime.2.2.2 l hl
  exact (subtract_rate hh.1 hh.2.1 hh.2.2 (hW l hl) hWb).1

theorem recoveredEstimate.geometry (h : recoveredEstimate ha hu φ m B n z y hi h₀ hS)
    (htime : Divided N S τ ℓ)
    (hconf : ∀ s ∈ Icc 0 S, Confined (frameRadius α b i) (W s - Wb s))
    (hp : ∀ s ∈ Icc 0 S, ∀ x : Point, ‖x‖ ≤ 3*frameRadius α b i → |x.2| ≤ 1/2 →
      Wb s x = 1 ∧ W s x = 1) :
    let P := division ha hu B n z y i N τ ℓ (barePath ha hu φ m B n z y hi h₀ hS) (W-Wb)
    ∀ l < P.N+1, ∀ t ∈ Ioo 0 (P.ℓ l),
      let s := t + P.τ l
      (∀ x ∈ RecoveryEnergy.central α b i, |x.2| ≤ 1/2 →
        P.G l t (TrialGap.axes (TrialUpdate.axis y (i+1) s) (span y first s (i+1)) x) = 1) ∧
      (∀ j < i+1, ∀ x ∈ tsupport (P.G l t), ∀ x' ∉ region α first y s j,
        span y first s j / 10 ≤ PV.radius (x'-x)) := by
  intro P l hl t ht s
  have hs : s ∈ Icc 0 S := htime.mem hl (Ioo_subset_Icc_self ht)
  refine h.glued hs (hconf s hs) ?_
  intro x _ hy
  have hd : 0 < frameRadius α b i := StripTimes.width_pos _ _
  exact plateau_difference (hconf s hs)
    (fun z hz h' => (hp s hs z (by linarith only [hz,hd]) h').2)
    (fun z hz h' => (hp s hs z (by linarith only [hz,hd]) h').1) x hy

theorem division_spatial (htime : Divided N S τ ℓ)
    (hW : ∀ l < N+1, Track (ℓ l) 6 (shifted (τ l) W) (time (ℓ l) (shifted (τ l) W))) :
    ∀ s ∈ Icc 0 S, ContDiff ℝ (4:ℕ) (W s) := by
  intro s hs
  obtain ⟨l,hl,t,ht,rfl⟩ := htime.cover hs
  exact ((hW l hl).value ht).of_le (by norm_num)

end GsqgSingular.BareTangent
