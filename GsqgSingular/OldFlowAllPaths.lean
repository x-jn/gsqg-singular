/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowWide
public import GsqgSingular.OldFlowLaunch
public import GsqgSingular.OldFlowBorel
public import GsqgSingular.BareTangentWind

@[expose] public section

/-!
# The common propagator on the full observed domain

The first horizontal coordinate is unrestricted. Later rows include
every horizontal coordinate bounded by the requested power of Q.
There is no bound on the number of switches between the two fields.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MeasureTheory MovingFrame Scales FrameChain LayerScale
open TrialUpdate (Trials)
open TrialWidths (TailBound)
open OldField (rowVelocity)
open Causal.Observed (speed)
set_option maxRecDepth 4096

variable {α b first B c C c' C' S c₀ K m : ℝ} {ha : 1 < α} {hu : α < 2}
    {i j n p : ℕ} {Ω : ℕ → Schauder.Window} {z : Trials Ω α b first c C}
    {y : ℕ → Stage b} {f : ℕ → ℝ} {A : ℝ → Mat}

def domain (first m : ℝ) (y : ℕ → Stage b) : ℕ → ℝ → Set Point
  | 0 => cylinder first b
  | i+1 => wide b i (y i) m

theorem domain_convex (first m : ℝ) (y : ℕ → Stage b) (i : ℕ) (t : ℝ) :
    Convex ℝ (domain first m y i t) := by
  cases i with
  | zero =>
    let D : Point →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((FirstStretch.trivialFrame (T b)).B first t)
    let ρ := ((L b 0)⁻¹)^30
    intro x hx y hy a a' ha ha' he
    change |D x| ≤ ρ at hx
    change |D y| ≤ ρ at hy
    change |D (a • x + a' • y)| ≤ ρ
    rw [map_add,map_smul,map_smul,abs_le]
    exact (convex_Icc (-ρ) ρ) (abs_le.mp hx) (abs_le.mp hy) ha ha' he
  | succ i => exact narrow_convex _ _ _ _ _

theorem MeasuredRows.common (h : MeasuredRows ha hu B S c₀ K n j z y f p)
    (hfirst : 0 < j → FirstComparison ha hu B S n z y)
    (hs : S ≤ T b) (hi : i < j) (hm : m ≤ (p:ℝ)+1) :
    CommonGrowth (samples (rowVelocity ha hu B n z y i)
      (speed ha hu.le B (T_pos b) n z i) (domain first m y i)) (y i).F.g 0 S (Q b (i+1)^5) := by
  cases i with
  | zero => exact hfirst hi
  | succ i => exact h.wide hs hi hm

theorem MeasuredRows.selection (h : MeasuredRows ha hu B S c₀ K n j z y f p)
    (hfirst : 0 < j → FirstComparison ha hu B S n z y)
    (hp : FiniteHistory.physical ha hu n B z S) (hs : S ≤ T b)
    (hf : 0 < first) (hg : LayerScale.Growth b c' C' n (lengths y)) (ht : TailBound n z)
    (he : ∀ r ≤ n, Schauder.amplitude z r = amplitude α b first (lengths y) r)
    (hj : j ≤ n+1) (hi : i < j) (hm : m ≤ (p:ℝ)+1)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 S)))
    (hsel : Selected (samples (rowVelocity ha hu B n z y i)
      (speed ha hu.le B (T_pos b) n z i) (domain first m y i)) 0 S A) :
    ∃ Φ, Fundamental A 0 S Φ ∧ ∀ u ∈ Icc 0 S, ∀ v ∈ Icc u S,
      opE (Φ u v) = opE (Φ v u) ∧ opE (Φ u v) ≤ Q b (i+1)^5 * ((y i).F.g v / (y i).F.g u) :=
  trial_propagator hp hs hf hg ht he (by omega) (h.common hfirst hs hi hm) hA hsel

theorem MeasuredRows.chords {X Y : ℝ → Point} {η : ℝ → ℝ}
    (h : MeasuredRows ha hu B S c₀ K n j z y f p)
    (hfirst : 0 < j → FirstComparison ha hu B S n z y)
    (hp : FiniteHistory.physical ha hu n B z S) (hs : S ≤ T b)
    (hf : 0 < first) (hg : LayerScale.Growth b c' C' n (lengths y)) (ht : TailBound n z)
    (he : ∀ r ≤ n, Schauder.amplitude z r = amplitude α b first (lengths y) r)
    (hj : j ≤ n+1) (hi : i < j) (hm : m ≤ (p:ℝ)+1)
    (hx : Measurable X) (hy : Measurable Y) (hη : Measurable η)
    (hxy : ∀ᵐ t, t ∈ Icc 0 S →
      X t ∈ domain first m y i t ∧ Y t ∈ domain first m y i t ∧ η t ∈ Icc 0 1) :
    let M := mixedMean (rowVelocity ha hu B n z y i)
      (speed ha hu.le B (T_pos b) n z i) X Y η
    ∃ Φ, Fundamental M 0 S Φ ∧ ∀ u ∈ Icc 0 S, ∀ v ∈ Icc u S,
      opE (Φ u v) = opE (Φ v u) ∧ opE (Φ u v) ≤ Q b (i+1)^5 * ((y i).F.g v / (y i).F.g u) := by
  have hi' : i ≤ n := by omega
  have hU := BareTangent.wind_regular ha hu B n z y hi' hp.2.positive hs
  exact trial_mixed hp hs hf hg ht he hi' hU (h.common hfirst hs hi hm)
    (fun _ _ => domain_convex _ _ _ _ _) hx hy hη hxy

end GsqgSingular.OldFlow
end
