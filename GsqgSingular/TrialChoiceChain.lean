/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceApply
public import GsqgSingular.TrialChoiceGraph
public import GsqgSingular.BareTangentChain

@[expose] public section

/-! # Recovering the exterior flow and the comparison profiles at the trial fixed point -/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.TrialChoice
open Scales FrameChain SmoothStability StripMollify TrialInitial Causal.Observed
open TrialUpdate (Domain Entry box phased agrees)

variable {α b first c C τ c₀ m A B M : ℝ} {n : ℕ} {d : WaveBounds}
  {K H J : ℕ → ℝ} {ha : 1 < α} {hu : α < 2}
  {s : Domain α b first c C K → ℝ → Path → Prop}
  {r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop}
  {o : ℕ → Entry (Domain α b first c C K) b} {x : Domain α b first c C K}
  {g : Path} {W : ℕ → Path}

open RecoveryEnergy FiniteHistory LayerScale
open RecoveryEnergy.Geometry (Motion)
open PV.Convolution.Growth (Gevrey)
open BareTangent (recoveredEstimate eventually_chain)
variable {e D κ U : ℝ} {φ : ℝ → ℝ}

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

/-- The prefix assumptions below are on the energy and the support.
The old-flow estimate and exact agreement of the matrices are consequences.
It suffices to glue each packet to its recovered bare comparison. -/
theorem with_exterior (ha : 1 < α) (hu : α < 2) (hd : d.good)
    (hc : 0 < c) (hC : 1 ≤ C) (hA : 1 ≤ A)
    (ht : 0 < τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀) (h₀' : c₀ ≤ 1)
    (he : 0 < e) (he' : e ≤ 1/10) (hp : Band.Bump e φ) (hg : Gevrey univ φ)
    (hκ : 0 < κ) (hD : 0 ≤ D) (hU : 0 ≤ U) :
    ∃ k₀ > 0, ∀ {k β : ℝ} {m : ℕ}, k₀ ≤ k → 1 ≤ β → β+5 ≤ m →
    ∃ Λ > 0, ∀ (J : ℕ → ℝ), ∀ᶠ b : ℝ in atTop,
    ∀ {first M : ℝ} {n : ℕ} (B : ℝ) {K H : ℕ → ℝ}
      (x : Domain α b first c C K)
      {r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop}
      (o : ℕ → Entry (Domain α b first c C K) b) {g : Path} {W : ℕ → Path},
      laws d α b c C τ c₀ → 0 < first → first ≤ 1 → L b 0 ^ (-price α) ≤ first^α →
      Projected ha hu B n (spectral ha hu B e D κ φ n) (charts e U κ c₀ φ r)
        M A m τ c₀ d H J o → agrees n o x →
      Row ha hu B n (spectral ha hu B e D κ φ n) (charts e U κ c₀ φ r)
        M A m d H J o x g W → M ≤ 2*A →
      let y := fun i => (o i).y x
      (∀ i < n, Motion x y i (W i) (T b)) →
      (∀ S, ∀ hS : S ∈ Ioc 0 (T b), ∀ hphys : physical ha hu n B x S,
        Bounds ha hu B S (β+3) m n x y W → Plateaus ha hu B S n x y →
        Nested ha hu B S n x y → Observation ha hu B S Λ n x y →
        OldFlow.Tight ha hu B S n x y →
        ∀ i, ∀ hi : i < n,
          recoveredEstimate ha hu φ m B n x y hi.le hphys.2.positive hS.2 →
          ∃ P', Comparison ha hu B S k m β n x y i (W i) P') →
      (∃ E : Fin 1 → ℝ → ℝ, Preparation ha hu B k m β (β+3) n x y W E) ∧
      recovery ha hu b first (β+3) (1/2) 3 n B x (lengths y) ∧
      ∀ S ∈ Ioc 0 (T b), physical ha hu n B x S →
        Margins ha hu B S (β+3) m n x y W ∧
        Plateaus ha hu B S n x y ∧ Nested ha hu B S n x y := by
  obtain ⟨k₀,hk₀,hprepare⟩ := prepare ha hu hd hc hA ht.le ht' h₀ C
  refine ⟨k₀,hk₀,?_⟩
  intro k β m hk hβ hm
  have hm' : 1 ≤ m := by exact_mod_cast (by linarith : 1 ≤ (m:ℝ))
  obtain ⟨Λ,hΛ,hready⟩ := hprepare hk hβ hm
  refine ⟨Λ,hΛ,?_⟩
  intro J
  filter_upwards [hready J,eventually_chain ha hu hd hc hC ht ht' h₀ h₀'
    hm' he he' hp hg hκ hD hU (by linarith : 0 ≤ β+3) (price α)] with b h₁ h₂
  intro first M n B K H x r o g W hl hf hf' hfloor ho hx hrow hM y hv hglue
  obtain ⟨hstart,hstep⟩ := h₂ B x o hf hf' hfloor hl ho hx hrow.placed.starts
  apply h₁ B x o hl hf hf' hfloor ho hx hrow hM hv hstart
  intro S hS hphys hbnd hpl hn hs hobs
  have hcharts := hrow.graphs hS.2 hs
  obtain ⟨htight,hconf,hbare⟩ := hstep S hS.2 hphys hpl W hbnd (n+1) (Nat.le_succ n)
    le_rfl (fun i hi => (hobs.2 i (Nat.le_of_lt_succ hi)).1) hcharts
  refine ⟨?_,hconf ⟨S,hS.1.le,hS.2⟩ le_rfl⟩
  intro i hi
  exact hglue S hS hphys hbnd hpl hn hobs htight i hi (hbare i (Nat.lt_succ_of_lt hi))

end GsqgSingular.TrialChoice
