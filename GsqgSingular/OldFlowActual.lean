/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowCover
public import GsqgSingular.OldFlowMeasured
public import GsqgSingular.BareTangentWind
public import GsqgSingular.OldFlowBorel

@[expose] public section

/-!
# Physical propagators and both forced path budgets on an observed row
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter MeasureTheory MovingFrame Scales FrameChain LayerScale
open TrialUpdate (Trials)
open BareTangent (previousStage previousWidth)
open Causal.Observed (speed)
open OldField (rowVelocity)
set_option maxRecDepth 4096

variable {α b first B c C c' C' S : ℝ} {ha : 1 < α} {hu : α < 2}
    {n i : ℕ} {Ω : ℕ → Schauder.Window} {z : Trials Ω α b first c C}
    {y : ℕ → Stage b} {A : ℝ → Mat}

def zone (first : ℝ) (y : ℕ → Stage b) (i : ℕ) :=
  narrow (previousStage y i).F (previousWidth b first i) (L b i) (L b i ^ 6)

theorem Covered.propagator
    (h : Covered ha hu B S n z y i) (hp : FiniteHistory.physical ha hu n B z S)
    (hs : S ≤ T b) (hf : 0 < first) (hg : LayerScale.Growth b c' C' n (lengths y))
    (hm : TrialWidths.TailBound n z)
    (he : ∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j)
    (hi : i ≤ n) (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 S)))
    (hsel : Selected (samples (rowVelocity ha hu B n z y i)
      (speed ha hu.le B (T_pos b) n z i) (zone first y i)) 0 S A) :
    ∃ Φ, Fundamental A 0 S Φ ∧ ∀ u ∈ Icc 0 S, ∀ v ∈ Icc u S,
      opE (Φ u v) = opE (Φ v u) ∧ opE (Φ u v) ≤ Q b (i+1)^5 * ((y i).F.g v / (y i).F.g u) := by
  obtain ⟨a,_,hgrowth⟩ := h
  exact trial_propagator hp hs hf hg hm he hi hgrowth hA hsel

theorem Covered.chords {X Y : ℝ → Point} {η : ℝ → ℝ}
    (h : Covered ha hu B S n z y i) (hp : FiniteHistory.physical ha hu n B z S)
    (hs : S ≤ T b) (hf : 0 < first) (hg : LayerScale.Growth b c' C' n (lengths y))
    (hm : TrialWidths.TailBound n z)
    (he : ∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j)
    (hi : i ≤ n)
    (hx : Measurable X) (hy : Measurable Y) (hη : Measurable η)
    (hxy : ∀ᵐ t, t ∈ Icc 0 S →
      X t ∈ zone first y i t ∧ Y t ∈ zone first y i t ∧ η t ∈ Icc 0 1) :
    let M := mixedMean (rowVelocity ha hu B n z y i)
      (speed ha hu.le B (T_pos b) n z i) X Y η
    ∃ Φ, Fundamental M 0 S Φ ∧ ∀ u ∈ Icc 0 S, ∀ v ∈ Icc u S,
      opE (Φ u v) = opE (Φ v u) ∧ opE (Φ u v) ≤ Q b (i+1)^5 * ((y i).F.g v / (y i).F.g u) := by
  obtain ⟨a,_,hgrowth⟩ := h
  have hU := BareTangent.wind_regular ha hu B n z y hi hp.2.positive hs
  exact trial_mixed hp hs hf hg hm he hi hU hgrowth (fun _ _ => narrow_convex _ _ _ _ _)
    hx hy hη hxy

theorem both_budgets (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, ∀ {first B c C c' C' S : ℝ} {n i : ℕ}
      {W : ℕ → Schauder.Window} {z : Trials W α b first c C} {y : ℕ → Stage b},
      S ≤ T b → 0 < first → LayerScale.Growth b c' C' n (lengths y) →
      TrialWidths.TailBound n z →
      (∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j) →
      i ≤ n → Covered ha hu B S n z y i →
      let F := (previousStage y i).F
      let v := previousWidth b first i
      let k := (y i).F.δ (w b i)
      let l := L b i
      ∃ a, Supports F v l a S (speed ha hu.le B (T_pos b) n z i) k (allowance l) ∧
        Supports F v l a S (rowVelocity ha hu B n z y i) k (allowance l/2) := by
  filter_upwards [eventually_exterior ha hu] with b hext
  intro first B c C c' C' S n i W z y hs hf hg hm he hi h F v k l
  obtain ⟨a,hconf,_⟩ := h
  exact ⟨a,hconf,hext hs hf hg hm he hi hconf⟩

end GsqgSingular.OldFlow
end
