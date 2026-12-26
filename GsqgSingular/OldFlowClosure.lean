/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowRows
public import GsqgSingular.OldFlowStrict
public import GsqgSingular.OldFlowCovered

@[expose] public section

/-!
# Strict improvement of the closed-support test on any physical prefix

The hypotheses are scalar bounds and graph data. Neither a strict support
condition nor a previously improved support radius is required. The
plateau condition is the separate, non-strict half of the geometric test.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Scales FrameChain FiniteHistory
open TrialUpdate (Trials Entry phased agrees)
open SmoothStability (Smooth)
open Causal.Observed (matrix first_width)
open RecoveryEnergy.Geometry (Time Confined)
set_option maxRecDepth 4096

variable {α c C τ c₀ m e κ D A J : ℝ} {φ : ℝ → ℝ} {d : WaveBounds}

set_option maxHeartbeats 1200000 in
theorem strict_prefix (ha : 1 < α) (hu : α < 2)
    (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (h₀ : 0 < c₀) (h₀' : c₀ ≤ 1)
    (hm : 1 ≤ m) (he : 0 < e) (he' : e ≤ 1/10) (hp : Band.Bump e φ)
    (hκ : 0 < κ) (hD : 0 ≤ D) (hA : 0 ≤ A) (hJ : 0 ≤ J) (P : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {Ω : ℕ → Schauder.Window} {first : ℝ} {n : ℕ}
      (B : ℝ) (z : Trials Ω α b first c C)
      {s : Trials Ω α b first c C → Wave → Smooth → Prop}
      {r : ℕ → Trials Ω α b first c C → Stage b → Wave → Smooth → Prop}
      (o : ℕ → Entry (Trials Ω α b first c C) b),
      0 < first → first ≤ 1 → L b 0 ^ (-P) ≤ first^α →
      laws d α b c C τ c₀ → phased Ω s r d α c C τ c₀ n o → agrees n o z → Starts n z →
      let y := fun i => (o i).y z
      let f := fun i => ((o i).wave z).f
      Confined ha hu B n z y ⟨0,left_mem_Icc.mpr (T_pos _).le⟩ ∧
      ∀ S ≤ T b, physical ha hu n B z S → RecoveryEnergy.Plateaus ha hu B S n z y →
        ∀ W : ℕ → Path, RecoveryEnergy.Bounds ha hu B S J m n z y W →
        ∀ j, n ≤ j → j ≤ n+1 →
        (∀ i < j, EqOn (y i).M (matrix ha hu.le B (T_pos b) n z i) (Icc 0 S)) →
        Graphs ha hu B S e D A κ c₀ φ n j z y f W →
        Tight ha hu B S n z y ∧ (∀ t : Time b, t.val ≤ S → Confined ha hu B n z y t) ∧
          ∀ i < j, Covered ha hu B S n z y i := by
  obtain ⟨K,hk,hk',hcK,hrows⟩ := measured_rows ha hu hd hc hC hτ hτ' h₀ h₀'
    hm he he' hp hκ hD hA P 0
  filter_upwards [hrows,trial_support ha hu hJ hd hc hC hτ hτ' h₀ h₀' hk hk' hcK P,
    eventually_path_bounds hd hc hC (zero_lt_one.trans ha) hu hτ hτ' h₀ h₀'
      (hC.trans hcK) hk' P] with b h hs hpath
  intro Ω first n B z s r o hf hf' hfloor hl ho hz hstart y f
  obtain ⟨hinit,hstep⟩ := hs B z o hf hf' hfloor hl ho hz hstart
  refine ⟨hinit.confined hf _ le_rfl,?_⟩
  intro S hS hphys hflat W hbounds j hnj hj hM hgraphs
  have hmeas := h o hf hf' hfloor hl ho hz hS hphys hj hflat hbounds hM hgraphs
  have ht := hstep S hS hphys m W hbounds (hmeas.locals hnj)
  refine ⟨ht,ht.confined hf,?_⟩
  intro i hi
  exact hpath.covered hcK hk ⟨hphys.2.positive.le,hS⟩ (first_width ha hf hf' hfloor)
    ho z hj hmeas hi

end GsqgSingular.OldFlow
end
