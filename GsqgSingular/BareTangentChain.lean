/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentCoverage
public import GsqgSingular.OldFlowClosure

@[expose] public section

/-!
# Uniform trial estimates from the older graph descriptions

The first frequency and the integer period specify the first width.
The first graph is only used when at least one row is requested.
No estimate on an unknown positive-time bare profile occurs in the input.
-/

noncomputable section
namespace GsqgSingular.BareTangent
open Set Real Filter Scales FrameChain FiniteHistory
open TrialUpdate (Trials Entry phased agrees)
open SmoothStability (Smooth)
open Causal.Observed (matrix)
open RecoveryEnergy.Geometry (Time Confined)
open OldFlow (Graphs Tight Starts SeedGraph)
open PV.Convolution.Growth (Gevrey)

variable {α b c C τ c₀ e κ D A J first B S f : ℝ} {φ : ℝ → ℝ} {d : WaveBounds}
    {m n : ℕ} {Ω : ℕ → Schauder.Window} {z : Trials Ω α b first c C}
    {ha : 1 < α} {hu : α < 2}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
theorem eventually_chain (ha : 1 < α) (hu : α < 2)
    (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (h₀ : 0 < c₀) (h₀' : c₀ ≤ 1)
    (hm : 1 ≤ m) (he : 0 < e) (he' : e ≤ 1/10) (hp : Band.Bump e φ)
    (hgev : Gevrey univ φ) (hκ : 0 < κ) (hD : 0 ≤ D) (hA : 0 ≤ A) (hJ : 0 ≤ J)
    (P : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {Ω : ℕ → Schauder.Window} {first : ℝ} {n : ℕ}
      (B : ℝ) (z : Trials Ω α b first c C)
      {s : Trials Ω α b first c C → Wave → Smooth → Prop}
      {r : ℕ → Trials Ω α b first c C → Stage b → Wave → Smooth → Prop}
      (o : ℕ → Entry (Trials Ω α b first c C) b),
      0 < first → first ≤ 1 → L b 0 ^ (-P) ≤ first^α →
      laws d α b c C τ c₀ → phased Ω s r d α c C τ c₀ n o → agrees n o z → Starts n z →
      let y := fun i => (o i).y z
      let g := fun i => ((o i).wave z).f
      Confined ha hu B n z y ⟨0,left_mem_Icc.mpr (T_pos _).le⟩ ∧
      ∀ (S : ℝ) (hS : S ≤ T b) (hphys : physical ha hu n B z S),
        RecoveryEnergy.Plateaus ha hu B S n z y →
        ∀ W : ℕ → Path, RecoveryEnergy.Bounds ha hu B S J m n z y W →
        ∀ j, n ≤ j → ∀ hj : j ≤ n+1,
        (∀ i < j, EqOn (y i).M (matrix ha hu.le B (T_pos b) n z i) (Icc 0 S)) →
        Graphs ha hu B S e D A κ c₀ φ n j z y g W →
        Tight ha hu B S n z y ∧ (∀ t : Time b, t.val ≤ S → Confined ha hu B n z y t) ∧
          ∀ i, ∀ hi : i < j, recoveredEstimate ha hu φ m B n z y
            (Nat.le_of_lt_succ (hi.trans_le hj)) hphys.2.positive hS := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  filter_upwards [OldFlow.strict_prefix ha hu hd hc hC hτ hτ' h₀ h₀' hm' he he' hp
    hκ hD hA hJ P, eventually_covered ha hu hd hc hm he' hp hgev C c₀ P]
      with b hstrict hrow
  intro Ω first n B z s r o hf hf' hfloor hl ho hz hstart y g
  obtain ⟨hinit,hstep⟩ := hstrict B z o hf hf' hfloor hl ho hz hstart
  refine ⟨hinit,?_⟩
  intro S hS hphys hflat W hbounds j hnj hj hM hgraphs
  obtain ⟨ht,hconf,hcover⟩ := hstep S hS hphys hflat W hbounds j hnj hj hM hgraphs
  refine ⟨ht,hconf,?_⟩
  intro i hi
  exact hrow B z o hf hfloor hl ho hz hphys.2.positive hS hflat hj hM hgraphs i hi (hcover i hi)

end GsqgSingular.BareTangent
