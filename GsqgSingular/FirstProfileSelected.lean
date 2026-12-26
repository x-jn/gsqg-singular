/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileCarrier
public import GsqgSingular.FirstProfileInitial
public import GsqgSingular.FirstProfileWeights
public import GsqgSingular.FirstProfileWiden
public import GsqgSingular.CarrierStripTraces

@[expose] public section

/-!
# A selected correction gives the physical graph inputs

This step keeps the omitted carrier potential in the correction
equation. The radius estimate is converted to an error in the
ordinary strip space before restricting to the physical variables.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open GraphLevel GraphLevel.ErrorMode Horizontal
open Horizontal.KernelData (Strip Hermitian)
open Propagator PacketBudget
open Carrier.Lift (startCost leadCost tailCost Entries TraceBounds)
open scoped Real

variable {L e f B U P : ℝ} {m n N p : ℕ} {hN : 0 < N}
  {W : Weights (Time.J (FirstStretch.time L))} {D : Family e m}
  {φ : ℝ → ℝ} {u : ℝ → ℂ} {a : Path} {Z : Carrier.Coeff}
  {d : coefficientData} {K : ℕ → ℝ}

def carrierTrace (U L : ℝ) (p : ℕ) (d : coefficientData) (j : ℕ) :=
  startCost U p d j * L^(-78:ℝ)

def correctionTrace (α L : ℝ) (m : ℕ) (K : ℕ → ℝ) (j : ℕ) :=
  K j * L^(-ballPower α m)

def selectedTrace (α f U L : ℝ) (m p : ℕ) (d : coefficientData) (K : ℕ → ℝ) :=
  tracePrice f (carrierTrace U L p d) (correctionTrace α L m K)

theorem selectedTrace_nn (α : ℝ) (hf : 0 < f) (U L : ℝ) (m p : ℕ)
    (d : coefficientData) (K : ℕ → ℝ) (j : ℕ) :
    0 ≤ selectedTrace α f U L m p d K j :=
  tracePrice_nn hf _ _ j

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2000000

theorem of_selected (R : D.TorusResponse W (Mixed.first N hN))
    (hL : 1 ≤ L) (hT : 0 < FirstStretch.time L) (h : Band.Bump e φ) (hm : 5 ≤ m)
    (hq : D.q = fun y => (signedDensity φ y:ℂ))
    (hc : D.c = GraphKernel.greenConstant D.α) (hχ : D.χ = fun _ => 1)
    (hw : ∀ t, W.w t = 1) (hω : ∀ t, W.ω t = f)
    (hgrid : f*D.L = 2*π*N)
    (s : Carrier.Solution D.α e f (L^(-40:ℝ)) φ u p Z)
    (A : Carrier.Region D.α e f φ) (res : Carrier.Resolves D.α e f (L^(-40:ℝ)) φ)
    (hmode : Band.SmoothWave e φ (D.α-1) f (L^(-40:ℝ)) u)
    (hp : 1 ≤ p) (hd : ∀ b, ∀ i ∈ Carrier.pairs p, 0 ≤ d b i)
    (hsize : Entries p e (L^(-40:ℝ)) Z d)
    (hf : 0 < f) (hf' : f ≤ U) (hU : 1 ≤ U) (hρ : ∀ t, W.ρ t ≤ U)
    (hB : 1 ≤ B) (hlead : leadCost U U m d + 1 ≤ B)
    (htail : tailCost U U p d m + (1+U)^m ≤ L)
    (hsmall : B * FirstStretch.freq L ≤ 1/32) (hP : priceAt D.toKernelData B ≤ P)
    {hn : n+1 ≤ m} {z g : Strip W (Mixed.first N hN) e m}
    (hz : ‖z‖ ≤ (1+f)^m * firstJetWeight (jetRatio D.α L) (1/L^78) m 0 *
      L^(-ballPower D.α m))
    (hg : ‖g‖ ≤ B * FirstStretch.freq L)
    (hr : Hermitian z) (ho : ∀ t, Time.OddAt z t)
    (hi : TraceBounds hT.le z K (L^(-ballPower D.α m))) :
    let w := Carrier.Lift.wave W (Carrier.Lift.first N hN) m s.regular (carrierAmplitude L f) p
    let r := Carrier.Lift.defect (Carrier.Lift.first N hN) R.plane s A (carrierAmplitude L f)
    Time.Trace hT.le (w+z) g (fun t => PeriodicYoung.potential D.α D.δ (a t)) →
    Time.Follows hT.le z (Time.scaledX hn (R.plane.L z + R.source w z g r)) →
    GraphData D.α L D.L D.δ f e P (2^m) N (selectedTrace D.α f U L m p d K)
      φ u a (restored hT.le (w+z)) := by
  intro w r exterior correct
  let hν := Carrier.Lift.first N hN
  let v := Carrier.Lift.wave W hν m s.regular (carrierAmplitude L f) 1
  have hpos := zero_lt_one.trans_le hL
  have ha (t) : |carrierAmplitude L f t| ≤ L^(-78:ℝ) :=
    (amplitude_bound hpos hf t).trans_eq (first_freq hpos).symm
  have hbounds := Carrier.Lift.strip_at_scale hν m s A res hp hd hsize
    (fun t => (hω t).trans_le hf') (zero_le_one.trans hU) hρ hL hw ha
  have hv : ‖v‖ ≤ leadCost U U m d * FirstStretch.freq L :=
    hbounds.1.trans_eq (by rw [first_freq hpos])
  have hw' : ‖w-v‖ ≤ tailCost U U p d m * L^2 * FirstStretch.freq L ^ 2 :=
    hbounds.2.1.trans_eq (by rw [first_freq hpos])
  have herr := pair_error hpos htail hw' (hz.trans (correction_size hL hf hf' D.α m))
  obtain ⟨h₁,_,h₂⟩ := strip_error hL hB hlead hv hg herr
  have hw₀ := (Carrier.Lift.first_traces hN W m hT.le s A res hp hd hsize hU hL ha).1
  have h₃ := Time.hermitian_add
    (Carrier.Lift.solution_hermitian W hν m (carrierAmplitude L f) s A res hmode p) hr
  have h₄ := Carrier.Lift.solution_odd W hν m (carrierAmplitude L f) s A res hmode p
  have h₅ : AtStart e (FirstStretch.time L) f (selectedTrace D.α f U L m p d K)
      (restored hT.le (w+z)) := trace_start
    (A := carrierTrace U L p d) (B := correctionTrace D.α L m K) (w := w) (z := z)
    hT.le D.small D.upper hf hw₀ hi
  apply GraphData.widen hpos hP
  exact of_carrier R hpos hT h hm hq hc hχ (fun t => (hw t).le) hω hgrid s A
    (hn := hn) (z := z) (g := g) (zero_le_one.trans hB) hsmall h₁ hg h₂ h₃
    (fun t => (h₄.oddAt t).add (ho t)) exterior correct h₅

end GsqgSingular.FirstProfile
