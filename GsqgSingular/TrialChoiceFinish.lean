/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceMaterial

@[expose] public section

/-! # Complete row selection from the physical and Fourier bounds -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.TrialChoice

open MeasureTheory Scales FrameChain Propagator
open TrialUpdate (Domain box packetRate)
open EarlyEnergy (Parameters Selected project project_cont youngPath)
open EarlyEnergy.Stream.Joining (SheetEstimate Run)
open SlowGraph (Profile Prepared continuous_slice)
open MovingProfile (Timed RowFamily LateInput LatticeRows)
open PreparedYoung (spanBox)
open PacketBudget (mass rounds ballPower taper_window)
open LateIteration (Controlled TrackedRows PlainSmall)
open Responses (clockAt stretchAt chargeFactor)
open StripTimes (epsilon q nextScale)
open Band (density)
open LateGraph (observation)
open scoped ENNReal GsqgSingular.LateGraph.Moving

set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3800000

variable {a : Parameters} {b c C₀ C' τ e R t κ K η : ℝ}
  {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
  {w : StripProfile a.α e φ} {σ : Band.Scales (a.α-1) R e}
  {J B : ℕ → ℝ} {Z : Program w σ a.c η J} {n' : ℕ}

theorem material.lattice_rows (hc : 0 < c) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hr : a.c ≤ 1) (hr' : a.c = packetRate a.α c)
    (hlo : a.lo = FirstProfile.bottom a.α w.bump)
    (hhi : a.hi = FirstProfile.threshold a.α w.bump)
    (hstage : ∀ᶠ l : ℝ in atTop, Responses.Stage Z taper_window a.C a.H B t n' l)
    (hs : material a w σ Z c C' τ κ K hr B t n') :
    LatticeRows a c C' τ e κ K φ 8 (slowProfile a.lower a.upper σ w.bump) Z.A
      14 (truncation a.α) (energyOrder a.α) (jetOrder a.α) hr := by
  let Φ := slowProfile a.lower a.upper σ w.bump
  intro C₀ hC₀
  obtain ⟨Dg,Q₀,R₁,j,hg,hQ,hR,hR',hj,hpaths⟩ := hs C₀ hC₀
  obtain ⟨r,_,_,he⟩ := EarlyEnergy.Stream.Joining.input a Φ hC₀
    (show Φ.φ = φ from rfl) Z.nonneg R Z.A (fun _ => 0) Z.floor
  refine ⟨Dg,Q₀,R₁,j,fun _ => 1,r,hg,hQ,hR,hj,fun _ => zero_le_one,?_⟩
  filter_upwards [hpaths,eventually_all_L hstage,eventually_all_L Z.at_scale,
    components a hc ht ht' w.width w.thin hC₀ hr hr' (energyOrder a.α) (jetOrder a.α)]
    with b hrow hst hcell hcomp
  intro first B₀ cap n i Y P hf hf' hwidth hB hi hY had sel bg X
  obtain ⟨hTrace,⟨W⟩⟩ := hcell i
  have hW : W.l ∈ Icc a.lo a.hi := by rw [hlo,hhi]; exact W.freq
  refine ⟨W.l,hW,?_⟩
  intro F eq h hb hP Wb Zb lam D
  have hfreq : F.f ∈ Icc a.lo a.hi := eq.symm ▸ hW
  obtain ⟨u⟩ := hcomp hf hY had hfreq h hb bg hR' hj
  obtain ⟨_,hstart,hparams⟩ := hb.continuous had hfreq h hr
  obtain ⟨v⟩ := responses W (hb.motion had hfreq h hr) (fun _ => eq) (fun _ => rfl)
    hparams hstart
  have hε : epsilon (L b i) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (Real.rpow_nonneg (zero_le_one.trans (hb i).1) _))
  obtain ⟨std,hsmall,hctrl,hdy⟩ := u.evolution v hε (hst i)
  have hout := hrow hf hf' hwidth hB hi hY had sel bg W F eq hfreq h hb u v
    std hsmall hctrl hdy
  exact h.runs (fun x => ((hb i).2 had hfreq h x).rescale) (he (L b i)) rfl
    hTrace bg v (fun _ => rfl) u.f (hb.shearHat had hfreq h hr) u.E₀ u.E₁
    std hctrl hdy hout

end GsqgSingular.TrialChoice
