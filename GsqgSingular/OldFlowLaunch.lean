/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowCylinder
public import GsqgSingular.OldFlowRows

@[expose] public section

/-!
# Calibration for the full first cylinder

This estimate covers observation points outside the smaller box used
for the support test. Its constant is chosen separately, so it places
no additional requirement on that test.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Scales FrameChain LayerScale FiniteHistory
open TrialUpdate (Trials Entry phased agrees)
open SmoothStability (Smooth)
open FirstProfile GraphLevel
open FirstScale (waveCount first_mem)
open GraphKernel (firstWave)
open Causal.Observed (matrix speed)
open OldField (rowVelocity β₁)
set_option maxRecDepth 4096

variable {α b c C τ c₀ e κ D first : ℝ} {φ : ℝ → ℝ} {d : WaveBounds}
    {Ω : ℕ → Schauder.Window}

def FirstComparison (ha : 1 < α) (hu : α < 2) (B S : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) :=
  CommonGrowth (samples (rowVelocity ha hu B n z y 0)
    (speed ha hu.le B (T_pos b) n z 0) (cylinder first b)) (y 0).F.g 0 S (Q b 1^5)

set_option maxHeartbeats 1400000 in
theorem launch_cylinder (ha : 1 < α) (hu : α < 2)
    (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (h₀ : 0 < c₀) (h₀' : c₀ ≤ 1)
    (he : 0 < e) (he' : e ≤ 1/10) (hp : Band.Bump e φ) (hκ : 0 < κ) (hD : 0 ≤ D) (P : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {Ω : ℕ → Schauder.Window} {first B S : ℝ} {n : ℕ}
      {z : Trials Ω α b first c C}
      {s : Trials Ω α b first c C → Wave → Smooth → Prop}
      {r : ℕ → Trials Ω α b first c C → Stage b → Wave → Smooth → Prop}
      (o : ℕ → Entry (Trials Ω α b first c C) b),
      0 < first → first ≤ 1 → L b 0 ^ (-P) ≤ first^α →
      laws d α b c C τ c₀ → phased Ω s r d α c C τ c₀ n o → agrees n o z →
      S ≤ T b → physical ha hu n B z S →
      let y := fun i => (o i).y z
      let f := ((o 0).wave z).f
      EqOn (y 0).M (matrix ha hu.le B (T_pos b) n z 0) (Icc 0 S) →
      SeedGraph ha hu B S e D κ f φ n z → FirstComparison ha hu B S n z y := by
  obtain ⟨K₀,_,hcoef⟩ := OldField.uniform_coefficients ha hu hd.2.2.1 hd.2.2.2.1
    hκ he he' hp
  obtain ⟨A,hA,hb,hden⟩ := density_bounds hp
  obtain ⟨N,hN,hfirst⟩ := first_whole ha hu hc hp he' (mul_nonneg hA.le
    (by norm_num : (0:ℝ) ≤ 4)) (hd.2.2.1.trans_le hd.2.2.2.1) (price_nn hA.le hD) C P d.hi
  obtain ⟨D₀,hD₀⟩ := OldField.control ha
  obtain ⟨K,hk,hk',hcK,hK,hcost,_⟩ := comparison_constants K₀ C D₀ N (A*4) N (A*4) hd
  have hα := zero_lt_one.trans ha
  filter_upwards [hfirst,eventually_all_L (graph_small D),TrialWidths.eventually_tail hα hc C P,
    eventually_path_bounds hd hc hC hα hu hτ hτ' h₀ h₀' (hC.trans hcK) hk' P]
    with b h hsmall htail hpaths
  intro Ω first B S n z s r o hf hf' hfloor hl ho hz hS hphys y f hM hgraph
  obtain ⟨P₁,hP,β,μ,E,u,F',a,Z,J,hπ,hfreq,hseed,G,hreg,hmode,hre⟩ := hgraph
  have hfq : f ∈ Icc d.lo d.hi := (ho.1.2.2.1 z).1
  have hf₀ := hd.2.2.1.trans_le hfq.1
  have hm : 0 < waveCount α (L b 0) :=
    Nat.pos_of_ne_zero fun hm => hf.ne' (by rw [hfreq,hm]; simp)
  have hper := period_eq hm hπ hfreq
  have hw := period_large hf hf' hper
  have hleading := leading_regular hP hw hf hper G.admissible (signedDensity_smooth hp)
    hmode.smooth hπ
  have hprof := graph (M := firstWave u) (f := f) hP hw hf hper (L_pos b 0) hD hA.le (hsmall 0)
    G.admissible (GraphLevel.normalized hp he') (signedDensity_smooth hp) hb hden hreg hleading
    (fun _ ht => G.size _ (first_mem ht)) (fun _ ht => G.vertical _ (first_mem ht))
    G.temporal G.approximation
  have hg : LayerScale.Growth b c (budget d c₀ C) n (lengths y) := chain.growth_at hl ho z
  have ham : ∀ i ≤ n, Schauder.amplitude z i = amplitude α b first (lengths y) i :=
    fun i hi => (hz i hi).2
  have hY := OldField.eigen_harmonic G.admissible hmode hb
  have hobs : CylinderObserved ha hu B S N (A*4) (β₁ α (harmonic f (signedDensity φ) u))
      n z y f (OldField.strip φ) :=
    ⟨f,harmonic f (signedDensity φ) u,hY,rfl,
      h hP hf hf' hfloor hper hf₀ hfq.2 hfreq hf₀ hfq.2 hg ham hS hphys hseed hprof
        hY.toUniform⟩
  exact hobs.growth (hpaths.1.seed ho z) (hpaths.2.2 0).1 (OldField.strip_shear hp he')
    hD₀ (hcoef K hK hfq hmode hre) ⟨hphys.2.positive.le,hS⟩ hf hN hk hcK
    (by linarith only [hk,hcost]) hg (htail first hfloor Ω z n) ham hM

end GsqgSingular.OldFlow
end
