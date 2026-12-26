/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileRaw
public import GsqgSingular.MovingProfileTrace
public import GsqgSingular.SlowGraphNorm

@[expose] public section

/-! # Closing the tests at a trial point from the two physical graphs -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace GsqgSingular.MovingProfile

open Scales FrameChain
open EarlyEnergy (Parameters FrameData)
open TrialUpdate (Domain packetRate)
open TimeChange (freq)
open StripTimes (nextScale epsilon)
open GraphLevel (signedDensity scalarPath Admissible Event)
open GraphLevel.Estimates (Bounded)
open SlowGraph (Profile Prepared continuous_slice)
open LateProfile (halfPeriod)
open LateProfile.Plane (Samples Overlap copy)
open OldFlow (Crossing)

variable {e c τ κ K C₀ Dg Q₀ R β : ℝ} {N j l : ℕ}

theorem graphJets.enlarge {e B B₁ B₂ a T : ℝ} {lam : ℝ → ℝ} {Z : Event → ℝ}
    (h : graphJets e B B₁ a T lam Z) (hB : B₁ ≤ B₂) : graphJets e B B₂ a T lam Z :=
  fun t ht => ⟨(h t ht).1,(h t ht).2.1,(h t ht).2.2.enlarge hB⟩

set_option maxRecDepth 6000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1900000 in
theorem raw_trace (a : Parameters) (P₀ : Profile a.α e N)
    (hn : 9 ≤ N) (hR : 1 ≤ R) (hj : N ≤ j) (hl : a.C = l) (hl' : 0 < l)
    (hC₀ : 1 ≤ C₀) (hD : 1 ≤ Dg) (hQ : 1 ≤ Q₀) (hβ : 1 ≤ β)
    (hc : 0 < c) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (κ K : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
    ∀ {first B : ℝ} {n : ℕ} {cap : ℕ → ℝ} (h : Prepared P₀ a.C a.H C₀ a.lo a.hi R j (L b i))
      (F : RowFamily a b i (Domain a.α b first c a.H cap))
      {O : Domain a.α b first c a.H cap → ℝ → PreparedOld.Input a.α C₀ (L b i)}
      (hO : Continuous fun z : Domain a.α b first c a.H cap × Icc 0 (T b) => O z.1 z.2)
      (x : Domain a.α b first c a.H cap) (p : Stage b) (Z : Event → ℝ),
      let d := F.frame x
      let θ := TrialYoung.movingData a.lower a.upper.le B n i x p
      let Zb := h.sheet d (T_pos b) (continuous_slice (p := a.tune 8) (X := O) hO x)
      let Wb := h.family F (T_pos b) hO x
      let lam := TimeChange.freq F.f (T b) p.F.g
      let size := halfPeriod a.H (L b i)
      let U := scalarPath (signedDensity P₀.φ) lam (copy size Z Zb)
      i ≤ n → p.admissible c a.H τ i → d.Fitted p → Crossing a.α τ F.f i p (F.S x) →
      (∀ t ∈ Icc 0 (T b), Integrable (θ t) ∧
        PreparedYoung.size (θ t) ≤ PreparedYoung.sourceMass (16*packetRate a.α c) (L b i)) →
      LateInput a e κ K C₀ c Dg Q₀ F.f (F.S x) P₀.φ i p (O x) θ Z Zb →
      After a.α e κ K (packetRate a.α c) a.H C₀ (16*packetRate a.α c)
        a.C Dg F.f (F.S x) P₀.φ i p (O x) θ U ∧
      LateTrace a B β n l i x p d (O x) Wb U := by
  have hQ' := zero_le_one.trans hQ
  filter_upwards [late_trace a hl hl' hβ hQ' hC₀ P₀.bump P₀.positive P₀.small,
    eventually_ge_atTop (8:ℝ),eventually_all_L (eventually_ge_atTop (1:ℝ)),
    eventually_all_L (room a),eventually_all_L (SlowGraph.close_small 1 N)]
    with b htrace hb hL hroom hsmall
  intro i first B n cap h F O hO x p Z d θ Zb Wb lam size U hi had hfit hjoin hθ hraw
  obtain ⟨μ,u,Bt,hw,hjet,hκ,A,ho,hg,hlocal,hBt,hjets,hreg,hres⟩ := hraw
  have hx := continuous_slice (p := a.tune 8) (X := O) hO x
  have hpos := hjoin.1.2
  have hFreq : d.lam = lam := by
    rw [FrameData.lam,hfit.stretch,hfit.time]; rfl
  have Ab := h.window_admissible d (T_pos b) hx hpos
  obtain ⟨hP,hR',hR'',hcorr⟩ := hroom i
  obtain ⟨hlam,hχ,hd,hfr⟩ :=
    phase_range hb (hL i) ht ht' hc a.strain had F.frequency a.positive hjoin
  have hi' : 2^N * SlowGraph.sizeScale (L b i) ≤ epsilon (L b i)^2 := by
    simpa only [one_mul] using (hsmall i).2
  let S := FirstScale.duration (packetRate a.α c) F.f (nextScale (L b i))
  have hg' := h.graphNorm d (T_pos b) hx (zero_le_one.trans hR) hj (by omega)
    hQ hD hi' S F.f (p.speed a.α i)
  obtain ⟨Bt',_,hjets'⟩ := h.graphJets d (T_pos b) hx (zero_le_one.trans hR) hj hpos hn hQ
  have heq : Wb = scalarPath (signedDensity P₀.φ) d.lam Zb := rfl
  rw [hFreq] at heq hg' hjets'
  constructor
  · refine after_copy P₀.bump hpos hQ' hw hjet hκ hP A Ab ho hlam ?_
      hg hg' hlocal ?_ hres
    · exact fun t ht' _ => hcorr _ (hfr t ht')
    · exact fun t ht' => hθ t (Icc_subset_Icc_left (F.endTime x).1 ht')
  exact htrace i hi hfit hpos (fun t _ => congrFun heq t) A Ab ho hP
    hlam hχ hd a.positive (fun t ht' => (hfr t ht').1) hR' hR''
    (hBt.trans (le_max_left _ Bt')) (hjets.enlarge (le_max_left _ _))
    (hjets'.enlarge (le_max_right _ _)) hreg hres

end GsqgSingular.MovingProfile
end
