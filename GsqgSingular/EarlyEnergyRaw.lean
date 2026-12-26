/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyRun
public import GsqgSingular.EarlyEnergyTable
public import GsqgSingular.EarlyEnergySheet
public import GsqgSingular.LateIterationChoiceParity
public import GsqgSingular.LateIterationReflect

@[expose] public section

/-!
# The actual initial input used by the moving profile

Both parts of the joining estimate use the same finite iteration.
The spatially localized tail uses the original carrier coefficients,
and the lower-order evaluations of the backward solver are read using
the high-order trace estimates.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Set MeasureTheory Filter
open scoped ENNReal
namespace GsqgSingular.EarlyEnergy.Stream.Joining
open Horizontal Horizontal.VerticalJet Horizontal.Capped Propagator
open LateGraph StripTimes LateIteration
open Band (Scales density)
open GraphLevel (signedDensity Admissible)
open PacketBudget (cap mass rounds radius coefficientData)
open SlowGraph (Profile Prepared)

variable {a : Parameters} {e R Q K E l β B C₀ Ω ρ H₁ c₁ R₁ ω : ℝ}
  {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
  {m b d M i p n j : ℕ} {w : StripProfile a.α e φ} {σ : Scales (a.α-1) R e}
  {hm : 0 < m} {hp : GraphKernel.ProfileJet e m (signedProfile φ) Q}
  {A u : ℕ → ℝ} {P : Profile a.α e n} {T : coefficientData}
  {C₂ C₁ CQ : ℕ → ℕ → ℝ} {Z : Carrier.Coeff} {f : ℝ → ℂ} {h : Band.Bump e φ}

theorem SheetEstimate.run (he : SheetEstimate a P C₀ φ Ω p T A u l)
    (hφ : P.φ = φ) (hT : Table w σ m b d E K hm hp M i A l)
    (hb : Prepared P a.C a.H C₀ a.lo a.hi R₁ j l)
    (fr : FrameData (a.tune 8) a.H a.lo a.hi l) (ht : 0 < fr.T)
    {X : ℝ → PreparedOld.Input a.α C₀ l} (hX : ContinuousOn X (Icc 0 fr.T))
    (hs : fr.S < fr.T)
    (D : Motion (nextScale l) E) (hc : a.c ≤ D.c₀)
    (hD : D.f ∈ Icc (tunedRange w σ).lo (tunedRange w σ).hi)
    {U Y F} (q₀ : D.Solver w σ m b d K U Y F)
    (s : Run a.α e a.C a.H l (D.clock a.α b d) m p)
    (hr : s.Reads (Icc fr.S fr.T) fr.S)
    (hF : Leading w σ m b d M i D a.H a.C s.base)
    (hS : ∀ f, s.scheme.V f = q₀.pick hm hp (cap_nonneg a.C l) f)
    (hβ : 0 ≤ β) (hctrl : Controlled s.scheme (observation w σ m) s.row β B)
    (hw : Carrier.WaveAt a.α e R ρ H₁ (nextScale l) Ω c₁ φ h p T C₂ C₁ CQ ω f Z)
    (hcoeff : s.coeff = Carrier.prim a.α e ω (nextScale l ^ (-40:ℝ)) φ p Z)
    (hz : Admissible e (Icc fr.S fr.T) (signedDensity φ) (s.graph (hb.sheet fr ht hX)))
    (hthin : LateProfile.Thin e (s.graph (hb.sheet fr ht hX)) fr.S) :
    MovingProfile.InitialInput a e l fr.S φ A (fun _ => 1) u
      (hb.scalar fr ht hX) (s.profile (hb.sheet fr ht hX) φ fr.lam) := by
  have hbg : Admissible e (Icc fr.S fr.T) (signedDensity φ) (hb.sheet fr ht hX) := by
    rw [← hφ]
    exact hb.window_admissible fr ht hX hs
  let z := hr.initial (hb.sheet fr ht hX) fr.lam fr.join (uniqueDiffOn_Icc hs)
    (Run.clock_decay D a.α b d hc) hz hbg hthin (hb.sheet_thin fr ht hX fr.S)
    (fun _ hτ => hb.sheet_odd fr ht hX (Icc_subset_Icc_left fr.time.1 hτ))
  let W := D.clock a.α b d
  have hcarrier : CarrierPart z Ω p T := by
    refine CarrierPart.of_wave hw (W.r_pos W.a).le (W.r_mono W.early) ?_
    intro x y _
    exact congrArg (fun V => Carrier.traceValue 2 p 0 V
      (eta (grid a.H l) (radius a.α 30 l) 0) (W.r W.a) (x,y)) hcoeff
  have hpair : PairJets z A := hT.pair z D rfl hD hF q₀ s.scheme hS s.row
    hβ hctrl (fun k _ => hr.realizes k)
  exact he hb fr ht hX z (s.profile (hb.sheet fr ht hX) φ fr.lam)
    rfl rfl rfl rfl hcarrier hpair

theorem Run.reads {n₁ : ℕ} {B' : ℕ → ℝ} {δ C' : ℝ}
    (D : Motion (nextScale l) E)
    {U Y F} (q₀ : D.Solver w σ m b d K U Y F)
    (s : Run a.α e a.C a.H l (D.clock a.α b d) m p)
    (hS : ∀ f, s.scheme.V f = q₀.pick hm hp (cap_nonneg a.C l) f)
    (hstd : D.Standard w hm hp b d a.H a.C C' B' δ n₁)
    (hr : ∀ j ≤ rounds (mass a.C l), (s.scheme.run s.row j).Reflects)
    {I : Set ℝ} {t : ℝ} (ht : t ∈ I) (hmap : MapsTo s.clock I (Icc D.s 0))
    (hstart : s.clock t = D.s)
    (hrow : s.row.u = PreparedYoung.Packet.primitive
      ((D.clock a.α b d).admissible (cap_nonneg a.C l)) (radius a.α 30 l) p s.lead s.tail)
    (hlift : ∀ j ∈ Finset.Icc 2 p, ∀ x, ∀ y : domain e,
      YoungStrip.eval (grid a.H l) (ENNReal.ofReal (cap a.C l)) (D.clock a.α b d).W m x
        (D.clock a.α b d).left y (s.tail j) =
        ((D.clock a.α b d).r D.s : ℂ)^j * Carrier.synth s.coeff j x y) :
    s.Reads I t := by
  refine ⟨ht,hmap,hstart,⟨B' m,δ,hstd.cells m⟩,hrow,hlift,(hr 0 (Nat.zero_le _)).1,?_⟩
  intro i hi
  rw [hS]
  exact (q₀.pick_parity hm hp (cap_nonneg a.C l) _ (hr i hi.le).2.2.2).1

end GsqgSingular.EarlyEnergy.Stream.Joining
