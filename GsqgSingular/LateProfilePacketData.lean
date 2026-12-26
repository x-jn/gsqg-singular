/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfilePair
public import GsqgSingular.LateProfilePhysical
public import GsqgSingular.LateProfileFrame

@[expose] public section

/-!
# Quantitative conclusions for a single late packet

All expressions use a fixed run and its single central copy.
The scalar norm constant depends only on the bump and the width
of the label bands.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 145000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000
open Set
namespace GsqgSingular.LateProfile.Lattice
open LateGraph
open EarlyEnergy (Tuning FrameData)
open GraphLevel (Event bands shape signedDensity scalarPath)
open GraphLevel.Estimates (Bounded domain rescale)
open PacketBudget (radius start)
open TimeChange (longitudinal transverse)

variable {e l H lo hi B : ℝ} {φ : ℝ → ℝ} {p : Tuning}

def slicePrice (h : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10) :=
  (regular_pair h he he').choose

theorem slicePrice_nonneg (h : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10) :
    0 ≤ slicePrice h he he' := (regular_pair h he he').choose_spec.1

def Packet (e : ℝ) (φ : ℝ → ℝ) (d : FrameData p H lo hi l) (P : Moving)
    (f : ℝ → ℂ) (C D U : ℝ) (O : ℝ → PreparedOld.Input p.α B l)
    (θ : Path) (G b : Event → ℝ)
    (hs : MapsTo (TimeChange.clock d.T (clockSpeed d)) (Icc d.S d.T) (Icc P.a 0)) :
    Prop :=
  let ν := clockSpeed d
  let τ := TimeChange.clock d.T ν
  let χ := longitudinal d.F
  let β := transverse d.F
  let I := Icc d.S d.T
  let Z := Plane.copy (halfPeriod H l) G b
  let W := scalarPath (signedDensity φ) d.lam Z
  let Wb := scalarPath (signedDensity φ) d.lam b
  let κ := radius p.α 20 l
  GraphLevel.Admissible e I (signedDensity φ) Z ∧
  (∀ t ∈ I, ∀ x, ∀ y ∈ bands e, Z ((t,-x),-y) = -Z ((t,x),y)) ∧
  (∀ t, ∀ ht : t ∈ I, FinalBounds e l C (centerSpan p.α l) 14 P ⟨τ t,hs ht⟩
    (rescale Z t (d.lam t)) (principal (d.lam t) (P.r (τ t)) f)) ∧
  (∀ s ∈ TimeChange.span d.S d.T ν, s ∈ P.J →
    let t := TimeChange.physical d.S d.T ν s
    let F := (ν t)⁻¹ • graphDot e I Z t (d.lam t)
    Bounded (domain e) 13 (D*start l) F ∧
      ∀ z ∈ domain e, HasDerivWithinAt
        (fun u => Z ((TimeChange.physical d.S d.T ν u,d.lam t*z.1),z.2))
        (F z) (TimeChange.span d.S d.T ν) s) ∧
  (UniformSlices I U W ∧ UniformSlices I U Wb) ∧
  (∀ t ∈ I, ContDiff ℝ (10:ℕ) (defect I (ν t)
    (EarlyProfile.affine χ β t + PreparedOld.speed p.C H (d.lam t) (O t) +
      PreparedYoung.velocity p.α κ (θ t))
    (EarlyKernel.Kd p.α κ (W t)) W t)) ∧
  MovingProfile.fullResidual p.α l d.S d.T p.C B H ν d.lam χ β O θ W 10 ∧
  ∀ t ∈ I, CompactTail I (radius p.α 40 l) W Wb t

end GsqgSingular.LateProfile.Lattice
