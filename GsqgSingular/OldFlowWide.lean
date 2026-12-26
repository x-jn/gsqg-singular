/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowMeasuredRows
public import GsqgSingular.OldFlowSelection

@[expose] public section

/-!
# Measurable selections in wide successor tubes

For any requested real exponent one can choose the natural number
in the row measurements before the base scale, for instance its ceiling.
The estimate then applies simultaneously to every smaller exponent.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MeasureTheory MovingFrame Scales FrameChain LayerScale
open TrialUpdate (Trials)
open TrialWidths (TailBound)
open Causal.Observed (speed)
open OldField (rowVelocity)
set_option maxRecDepth 4096

theorem CommonGrowth.smaller {U V : Velocity} {g : ℝ → ℝ} {P P' : ℝ → Set Point}
    {S K : ℝ} (h : CommonGrowth (samples U V P) g 0 S K)
    (hp : ∀ t ∈ Icc 0 S, P' t ⊆ P t) : CommonGrowth (samples U V P') g 0 S K := by
  intro A hA
  apply h
  filter_upwards [hA] with t ht htime
  have h₀ := hp t htime
  have hm : samples U V P' t ⊆ samples U V P t :=
    union_subset_union (image_mono h₀) (image_mono h₀)
  exact closure_mono (convexHull_mono (𝕜 := ℝ) hm) (ht htime)

variable {α b first B c C c' C' S c₀ K m : ℝ} {ha : 1 < α} {hu : α < 2}
    {i j n p : ℕ} {Ω : ℕ → Schauder.Window} {z : Trials Ω α b first c C}
    {y : ℕ → Stage b} {f : ℕ → ℝ} {A : ℝ → Mat}

def wide (b : ℝ) (i : ℕ) (p : Stage b) (m : ℝ) :=
  narrow p.F (w b i) (L b (i+1)) (Q b (i+1)^m)

theorem MeasuredRows.wide (h : MeasuredRows ha hu B S c₀ K n j z y f p)
    (hs : S ≤ T b) (hi : i+1 < j) (hm : m ≤ (p:ℝ)+1) :
    CommonGrowth (samples (rowVelocity ha hu B n z y (i+1))
      (speed ha hu.le B (T_pos b) n z (i+1)) (wide b i (y i) m))
      (y (i+1)).F.g 0 S (Q b (i+2)^5) := by
  apply (h.2 i hi).2.smaller
  intro t ht x hx
  have ht' := Icc_subset_Icc_right hs ht
  have h₀ : Q b (i+1)^m ≤ Q b (i+1)^(p+1) := by
    rw [← Real.rpow_natCast,Nat.cast_add,Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_Q _ _) hm
  have hz := (narrow_mem (w_pos b i) ht').mp hx
  exact (narrow_mem (w_pos b i) ht').mpr ⟨hz.1.trans h₀,hz.2⟩

theorem MeasuredRows.propagator (h : MeasuredRows ha hu B S c₀ K n j z y f p)
    (hp : FiniteHistory.physical ha hu n B z S) (hs : S ≤ T b)
    (hf : 0 < first) (hg : LayerScale.Growth b c' C' n (lengths y)) (ht : TailBound n z)
    (he : ∀ r ≤ n, Schauder.amplitude z r = amplitude α b first (lengths y) r)
    (hj : j ≤ n+1) (hi : i+1 < j) (hm : m ≤ (p:ℝ)+1)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 S)))
    (hsel : Selected (samples (rowVelocity ha hu B n z y (i+1))
      (speed ha hu.le B (T_pos b) n z (i+1)) (OldFlow.wide b i (y i) m)) 0 S A) :
    ∃ Φ, Fundamental A 0 S Φ ∧ ∀ u ∈ Icc 0 S, ∀ v ∈ Icc u S,
      opE (Φ u v) = opE (Φ v u) ∧
        opE (Φ u v) ≤ Q b (i+2)^5 * ((y (i+1)).F.g v / (y (i+1)).F.g u) :=
  trial_propagator hp hs hf hg ht he (by omega) (h.wide hs hi hm) hA hsel

end GsqgSingular.OldFlow
end
