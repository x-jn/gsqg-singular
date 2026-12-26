/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileJoined
public import GsqgSingular.BareGluePrepared
public import GsqgSingular.EarlyEnergyGlue

@[expose] public section

/-! # Material comparison on each side of a moving interface -/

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

open EarlyEnergy (Parameters project youngPath)
open BareGlue (Track)
open UniformDecay (time)
open MovingProfile (Joins splice splice_left splice_right)
open GlobalEnergy (shifted)
variable {e β : ℝ} {φ : ℝ → ℝ} {l j : ℕ}

set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 6000
set_option maxHeartbeats 3200000

/-- Both comparisons use the map selected before the stopping time.
The measured field is needed only up to that stopping time. -/
theorem segments (a : Parameters) (hc : 0 < c) (hφ : Band.Bump e φ)
    (he : e ≤ 1/10) (hl : a.C = l) (hl' : 8 ≤ l) (hj : 8 ≤ j) (hβ : 8 ≤ β)
    (C' C₀ τ A : ℝ) : Joins a c C' C₀ τ β φ l j A := by
  filter_upwards [BareGlue.eventually_prepared (a.tune 8) hc hφ he hl hl'
    a.H C' (price a.α) A, eventually_all_L (EarlyEnergy.Stream.glue_room (a.tune 8))]
    with b hbare hroom
  intro first B cap n i Y P hf hf' hfloor _ _ had hsel z F Wb E U v V
    hfit hS hS' hmatch hstart hcb hs ht hsol hctrl hlater hsw
  have hwhole := hsel.whole F hfit.time z
  have hslow : v.Slow (a.tune 8) (L b i) F.T := by rw [hfit.time]; exact hs
  have htr : Track F.T 6 Wb (time F.T Wb) := by rw [hfit.time]; exact ht
  have hearly (t : ℝ) (ht' : t ∈ Icc 0 F.S) : V t = E t :=
    splice_left _ _ _ ht'
  have hlate (t : ℝ) (ht' : t ∈ Icc 0 (T b-F.S)) : V (t+F.S) = shifted F.S U t :=
    splice_right hmatch (T b) (show t+F.S ∈ Icc F.S (T b) from
      ⟨le_add_of_nonneg_left ht'.1,add_le_of_le_sub_right ht'.2⟩)
  obtain ⟨htrack,hfin,hpack⟩ := hlater
  refine ⟨hsw,F.S,E,v.dt (a.tune 8) (L b i) E,shifted F.S U,_,Wb,time (T b) Wb,
    hS.le,hS'.le,hsol.track.lower (a.tune 8).order,htrack,hearly,hlate,ht,hstart,?_,?_,?_⟩
  · intro t ht' x hx
    exact hs.slowOne t ht' x (by linarith)
  · refine finiteField.across hearly hlate ?_ hfin
    intro t ht'
    obtain ⟨hw,hq,_⟩ := hroom i
    have hreg := hctrl.eight (by change 10 ≤ 11; decide) hw hq hβ ht'
    rw [PacketBudget.q_scales] at hreg
    exact hreg
  intro y hy hg hz hi S hS₀ hpl hM hr
  have hE := hsel.observed.early_and_slow hfit hj hl hwhole hsol hctrl
    hslow htr hy hg hz hi hS₀.2 hpl hM
  refine ⟨hE.1,?_,hE.2,?_⟩
  · intro t h₁ h₂
    exact hpack t h₁ (hsel.observed.close hwhole hfit hj hy hg hz hS₀.2 hpl hM
      ⟨add_nonneg h₁.1 hS.le,h₂⟩)
  exact hbare hsel.observed hfit hj hwhole hslow hstart (by rw [hfit.time]; exact hcb)
    (had z) hf hf' hfloor hy hg hz hi hS₀ hpl hM hr

end GsqgSingular.TrialChoice
