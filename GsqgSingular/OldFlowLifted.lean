/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowDistance
public import GsqgSingular.BareTangentNarrow

@[expose] public section

/-!
# Intrinsic piecewise stability in an actual observed row

The physical width condition forces both endpoints into the central unit
square. Their terminal separation is therefore the shortest lift.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter MeasureTheory MovingFrame Scales FrameChain LayerScale
open TrialUpdate (Trials)
open BareTangent (previousStage previousWidth previous_pos)
open Causal.Observed (speed speed_regular speed_solenoidal)
open OldField (rowVelocity)
set_option maxRecDepth 4096

variable {α : ℝ}

set_option maxHeartbeats 1200000 in
theorem covered_intrinsic (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, ∀ {first B c C c' C' S : ℝ} {n i : ℕ}
      {Ω : ℕ → Schauder.Window} {z : Trials Ω α b first c C} {y : ℕ → Stage b},
      FiniteHistory.physical ha hu n B z S → S ≤ T b → 0 < first → 4*first*(L b 0)^6 ≤ 1 →
      LayerScale.Growth b c' C' n (lengths y) → TrialWidths.TailBound n z →
      (∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j) →
      i ≤ n → Covered ha hu B S n z y i →
      ∀ η : ℝ → ℝ, Measurable η → (∀ t ∈ Icc 0 S, η t ∈ Icc 0 1) →
      let W := blend (rowVelocity ha hu B n z y i) (speed ha hu.le B (T_pos b) n z i) η
      let k := (y i).F.δ (w b i)
      (∃ a, TorusSupports (previousStage y i).F (previousWidth b first i) (L b i) a S W k
        (allowance (L b i)/2)) ∧
      TorusSuffixes W k S (L b i) (Q b (i+1)^5) := by
  filter_upwards [covered_suffixes ha hu,BareTangent.eventually_small_width,eventually_gt_atTop 0,
    eventually_margins 0 0] with b h hwidth hb hmarg
  intro first B c C c' C' S n i Ω z y hp hs hf hf' hg hm he hi hcov η hη hw W k
  obtain ⟨⟨a,hsup⟩,hd⟩ := h hp hs hf hg hm he hi hcov η hη hw
  have hU := BareTangent.wind_regular ha hu B n z y hi hp.2.positive hs
  have hV := speed_regular hp hs i
  have hper : ∀ t ∈ Icc 0 S, Periodic (W t) := by
    intro t ht x j
    dsimp only [W,blend]
    rw [hU.periodic t ht x j,hV.periodic t ht x j]
  have hk : ∀ t ∈ Icc 0 S, 0 < k t :=
    fun _ ht => (y i).F.δ_pos (w_pos _ _) (Icc_subset_Icc_right hs ht)
  exact ⟨⟨a,hsup.on_torus hper⟩,hd.intrinsic hper hk hsup (previous_pos hf _ _) hs
    (hmarg i) (one_lt_L hb i)
    (fun _ ht => BareTangent.small_previous hg hi (Icc_subset_Icc_right hs ht) hf' hwidth)⟩

end GsqgSingular.OldFlow
end
