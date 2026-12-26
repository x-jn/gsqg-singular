/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowShape

@[expose] public section

/-!
# Passing once from completed finite windows to the genuine singular limit

Only one clock threshold and one successful trial are required per length.
The clock, agreement and profile choices need no compatibility across
different truncations. The trial caps, base and first width stay fixed.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Scales LayerScale FrameChain FiniteHistory StripLimit
open TrialUpdate (Domain)
set_option maxRecDepth 4096

variable {α b first c C C' τ D : ℝ} {K : ℕ → ℝ}

set_option maxHeartbeats 800000 in
theorem from_full_rows (ha : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hf : 0 < first) (hf' : first ≤ 1) (hc : 0 < c) (hC : 0 < C)
    (hC' : 0 < C') (ht : 0 < τ) (hD : 0 < D) (hK : ∀ i, 1 ≤ K i)
    (h : ∀ n, FullRow ha hu b first c C C' τ D K n) :
    ∃ (B : ℕ → ℝ) (z : ℕ → Domain α b first c C K),
      SingularLimit α (T b) (fun n => datum n (z n))
        (fun n => Clock.transported ha hu.le (B n) (datum n (z n))) ∧
      SymmetricSingularity α (T b) := by
  unfold FullRow at h
  choose B z g hrow using h
  have hg : ∀ n, LayerScale.Growth b c C' n (g n) := fun n => (hrow n).1
  obtain ⟨he,hinit,hp,_⟩ := recovered_estimates ha hu (by linarith : 0 < b) hf hc hC' hD
    (TrialUpdate.box_caps hf hf' hK) (B := B) (z := z) hg (fun n => (hrow n).2.1)
    (fun n => (hrow n).2.2.1) (fun n => (hrow n).2.2.2.1)
  have hlim := from_physical_rows ha hu hb hc hC' hf
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 3) hc hC ht
    (f := fun n => datum n (z n))
    (u := fun n => Clock.physicalVelocity ha hu.le (B n) (datum n (z n)))
    (fun n => (hrow n).2.2.1.2) he hg (fun n => (hrow n).2.2.2.2.1) hinit hp
    (fun n i hi t ht => ⟨strip_range ha hu (B n) (T_pos b) n (z n) i ht,
      (hrow n).2.2.2.2.2 i hi t ht⟩)
  exact ⟨B,z,hlim,hlim.even ha hu.le (fun n => datum_even n (z n))⟩

end GsqgSingular.OldFlow
end
