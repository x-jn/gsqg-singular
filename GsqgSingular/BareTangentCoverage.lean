/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentRecovered
public import GsqgSingular.OldFlowCover
public import GsqgSingular.OldFlowData

@[expose] public section

/-!
# From the covered old flow to each recovered bare profile

The graph of the first wave fixes its period. It is used only if
the cut actually includes an observed matrix.
-/

noncomputable section
namespace GsqgSingular.BareTangent
open Set Real Filter Scales FrameChain
open TrialUpdate (Trials Entry phased agrees)
open SmoothStability (Smooth)
open Causal.Observed (matrix)
open OldFlow (Graphs Covered SeedGraph)
open PV.Convolution.Growth (Gevrey)

variable {α b c C τ c₀ e κ D A first B S f : ℝ} {φ : ℝ → ℝ} {d : WaveBounds}
    {m n : ℕ} {Ω : ℕ → Schauder.Window} {z : Trials Ω α b first c C}
    {ha : 1 < α} {hu : α < 2}

theorem seed_period (h : SeedGraph ha hu B S e D κ f φ n z) :
    first = f / (FirstScale.waveCount α (L b 0) : ℝ) := by
  obtain ⟨P,hP,β,μ,E,u,F',a,Z,K,h₁⟩ := h
  exact h₁.2.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
theorem eventually_covered (ha : 1 < α) (hu : α < 2)
    (hd : d.good) (hc : 0 < c) (hm : 1 ≤ m) (he : e ≤ 1/10)
    (hp : Band.Bump e φ) (hgev : Gevrey univ φ) (C c₀ P : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {Ω : ℕ → Schauder.Window} {first τ : ℝ} {n : ℕ}
      (B : ℝ) (z : Trials Ω α b first c C)
      {s : Trials Ω α b first c C → Wave → Smooth → Prop}
      {r : ℕ → Trials Ω α b first c C → Stage b → Wave → Smooth → Prop}
      (o : ℕ → Entry (Trials Ω α b first c C) b),
      0 < first → L b 0 ^ (-P) ≤ first^α →
      laws d α b c C τ c₀ → phased Ω s r d α c C τ c₀ n o → agrees n o z →
      let y := fun i => (o i).y z
      let g := fun i => ((o i).wave z).f
      ∀ {S : ℝ} (h₀ : 0 < S) (hS : S ≤ T b),
        RecoveryEnergy.Plateaus ha hu B S n z y →
        ∀ {j} (hj : j ≤ n+1),
        (∀ i < j, EqOn (y i).M (matrix ha hu.le B (T_pos b) n z i) (Icc 0 S)) →
        ∀ {D A κ : ℝ} {W : ℕ → Path}, Graphs ha hu B S e D A κ c₀ φ n j z y g W →
        ∀ i, ∀ hi : i < j, Covered ha hu B S n z y i →
          recoveredEstimate ha hu φ m B n z y (Nat.le_of_lt_succ (hi.trans_le hj)) h₀ hS := by
  have hL : Tendsto (fun b => L b 0) atTop atTop := by
    simpa only [L_zero] using tendsto_exp_atTop
  filter_upwards [eventually_row ha hu hp he hgev hm hc C (budget d c₀ C) P,
    hL.eventually_ge_atTop 1,hL.eventually_ge_atTop (4*d.hi)] with b hrow h₁ h₂
  intro Ω first τ n B z s r o hf hfloor hl ho hz y g S h₀ hS hflat j hj hM D A κ W hgraphs i hi hcov
  have hin := Nat.le_of_lt_succ (hi.trans_le hj)
  have hfreq : g 0 ∈ Icc d.lo d.hi := (ho.1.2.2.1 z).1
  have hwidth := seed_period (hgraphs.1 ((Nat.zero_le i).trans_lt hi))
  have hsmall := (OldFlow.first_period_cost ha hu h₁ h₂
    (hd.2.2.1.trans_le hfreq.1) hfreq.2 hwidth).1
  have hpre := recovered_prefix hflat hf h₁ hsmall hin
  obtain ⟨a₀,hs,hgrowth⟩ := hcov
  exact hrow first hf hsmall hfloor Ω z B n y (ho.growth_at hl z)
    (RecoveryEnergy.matched_of_agrees hz) h₀ hS le_rfl i hin hpre
    (fun _ h => hM i hi h) hs hgrowth

end GsqgSingular.BareTangent
