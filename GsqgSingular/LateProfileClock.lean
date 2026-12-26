/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileDynamics
public import GsqgSingular.LateProfileRate

@[expose] public section

/-!
# The actual strip clock derivative of the selected graph

The horizontal phase is frozen while differentiating with respect
to the fast clock. Only after taking the derivative do we read it
in the norm at the current scale. The physical graph consists of
one central packet and the prepared slow background elsewhere.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3000000
set_option maxRecDepth 9500
open Set Filter MeasureTheory
namespace GsqgSingular.TrialChoice.Responses
open Horizontal Horizontal.Capped Propagator LateGraph
open LateProfile.Lattice
open LateProfile (graphDot clockSpeed)
open StripTimes PacketBudget
open EarlyEnergy (FrameData Tuning)
open Band (density)
open GraphLevel (Event bands shape)
open GraphLevel.Estimates (Bounded domain)
open LateIteration (Controlled)

variable {e R c₀ η H lo : ℝ} {φ : ℝ → ℝ} {p : Tuning} {m : ℕ}
    {J : ℕ → ℝ} {w : StripProfile p.α e φ} {σ : Band.Scales (p.α-1) R e}
    [IsProbabilityMeasure (density φ)]

theorem selected_clock (Z : Program w σ c₀ η J) (P₀ : SlowGraph.Profile p.α e m)
    (h14 : 14 ≤ m) (hH : 0 ≤ H) (hlo : 0 < lo) (B hi : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l : ℝ in atTop,
      ∀ {I : Type} [TopologicalSpace I] {W : Z.Cell l}
        {D : I → Motion (nextScale l) (clockPower p.α)}
        (v : Responses W D) (x : I)
        (f : Column p.α e (D x) H p.C)
        (Bhat : C((clockAt (D x)).Time,ℝ))
        (E₀ E₁ : Column p.α e (D x) H p.C → Column p.α e (D x) H p.C)
        {gain R₀ b ρ : ℝ} {k : ℕ}
        (h : SlowGraph.Prepared P₀ p.C H B lo hi R₀ k l)
        (d : FrameData p H lo hi l) (ht : 0 < d.T)
        {X : ℝ → PreparedOld.Input p.α B l}
        (hX : ContinuousOn X (Icc 0 d.T)),
        let ν := clockSpeed d
        let τ := TimeChange.clock d.T ν
        let T := Icc d.S d.T
        let P := clockAt (D x)
        let N := rounds (mass p.C l)
        let y := v.run x H p.C τ f Bhat E₀ E₁
        let Y := y.scheme.run y.row N
        let Zb := h.sheet d ht hX
        let G := LateProfile.Plane.copy b (y.graph Zb) Zb
        d.S < d.T → 0 ≤ R₀ → m ≤ k →
        TimeChange.Change d.S d.T ν → ContinuousOn ν T →
        Controlled y.scheme (observation w σ 14) y.row (ballPower p.α 14) gain →
        Y.Derivatives → LateProfile.Plane.Overlap e T ρ b (y.graph Zb) Zb → ρ < b →
        ∀ hs : MapsTo τ T (Icc P.a 0),
        (∀ t, ∀ ht' : t ∈ T,
          ((D x).stretch p.α (energyOrder p.α) (jetOrder p.α)).lam ⟨τ t,hs ht'⟩ = d.lam t) →
        ∀ s ∈ TimeChange.span d.S d.T ν, s ∈ P.J →
          let t := TimeChange.physical d.S d.T ν s
          let F := (ν t)⁻¹ • graphDot e T G t (d.lam t)
          Bounded (domain e) 13 (C*start l) F ∧
            ∀ z ∈ domain e, HasDerivWithinAt
              (fun u => G ((TimeChange.physical d.S d.T ν u,d.lam t*z.1),z.2))
              (F z) (TimeChange.span d.S d.T ν) s := by
  obtain ⟨C,hC,hprice⟩ := selected_derivative Z p.lower p.upper
    (zero_lt_one.trans_le p.mass) hH
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [hprice,LateProfile.full_clock_rate (H := H) (B := B) (hi := hi)
    p P₀ hlo] with l hp hr
  intro I _ W D v x f Bhat E₀ E₁ gain R₀ b ρ k h d ht X hX ν τ T P N y Y Zb G
    hS hR hk hn hv hball hY hO hρ hs hFreq s hs' hj t F
  have ht' : t ∈ T := hn.back hs'
  have hJ : τ t ∈ P.J := by
    rw [show τ t = s from hn.right hs']
    exact hj
  have htime := hn.clock_C1 hS hv
  have hb := h.window_admissible d ht hX hS
  have hpart := hp v x τ f Bhat E₀ E₁ (b := Zb) (t := t) (a := d.lam t) (ν := ν)
    hball hY (uniqueDiffOn_Icc hS) htime hb.smooth (hn.derivative _ ht')
    (hn.pos _ ht').le hs ht' hJ (hFreq t ht')
  refine ⟨hr h d ht hX hS hR hk 13 h14 t ht' G C (hpart.2 hO hρ),?_⟩
  have hP : P.a < 0 := P.early.trans_lt (neg_lt_zero.mpr P.Spos)
  have hfull : ContDiffOn ℝ 1 (y.graph Zb) (shape T (bands e)) :=
    graph_joint hP P₀.positive P₀.small (by decide : 0 < 14) hs htime hY.1
      (hY.evolves (by decide : 11+1 ≤ 14)).2 hb.smooth
  have hg : ContDiffOn ℝ 1 G (shape T (bands e)) := by
    intro z hz
    rcases LateProfile.Plane.locally hO hρ z with hc | hc
    · exact (hfull z hz).congr_of_eventuallyEq_of_mem hc hz
    · exact (hb.smooth z hz).congr_of_eventuallyEq_of_mem hc hz
  exact fun z hz => LateProfile.frozen_phase hn hs' hg z hz (d.lam t)

end GsqgSingular.TrialChoice.Responses
