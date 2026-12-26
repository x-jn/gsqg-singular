/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileNorm
public import GsqgSingular.MovingProfileRegion
public import GsqgSingular.MovingProfileDefect
public import GsqgSingular.MovingProfileRooms
public import GsqgSingular.BandSmoothDefs
public import GsqgSingular.TrialClosure
public import GsqgSingular.LateProfilePlane

@[expose] public section

/-! # Physical graph and error controls for a single late profile -/

noncomputable section
open Set
namespace GsqgSingular.MovingProfile

open Scales FrameChain
open EarlyEnergy (Parameters)
open TrialUpdate (packetRate)
open TimeChange (freq longitudinal transverse)
open StripTimes (nextScale)
open GraphLevel (signedDensity scalarPath Admissible Event)
open LateProfile (halfPeriod)
open LateProfile.Plane (Overlap copy)

variable {b : ℝ}

def LateInput (a : Parameters) (e κ K C₀ c Dg Q₀ f cut : ℝ) (φ : ℝ → ℝ)
    (i : ℕ) (p : Stage b) (O : ℝ → PreparedOld.Input a.α C₀ (L b i)) (θ : Path)
    (Z Zb : Event → ℝ) : Prop :=
  let l := L b i
  let v := p.speed a.α i
  let lam := TimeChange.freq f (T b) p.F.g
  let S := FirstScale.duration (packetRate a.α c) f (nextScale l)
  let I := Icc cut (T b)
  let P := halfPeriod a.H l
  let U := scalarPath (signedDensity φ) lam (copy P Z Zb)
  ∃ (μ : ℝ) (u : ℝ → ℂ) (Bt : ℝ),
    Band.SmoothWave e φ (a.α-1) f μ u ∧ Band.JetBound e u 1 K ∧
    (∀ x ∈ Band.I e, κ ≤ (u x).re) ∧
    Admissible e I (signedDensity φ) Z ∧ Overlap e I (extent a l) P Z Zb ∧
    graphNorm e Dg l cut (T b) S f Q₀ v lam Z ∧
    packetLocal a.α e l cut (T b) S f v lam Z u ∧
    0 ≤ Bt ∧ graphJets e Q₀ Bt cut (T b) lam Z ∧
    fullRegular a.α l cut (T b) a.C C₀ a.H v lam (longitudinal p.F)
      (transverse p.F) O θ U ∧
    fullResidual a.α l cut (T b) a.C C₀ a.H v lam (longitudinal p.F)
      (transverse p.F) O θ U 6

end GsqgSingular.MovingProfile
end
