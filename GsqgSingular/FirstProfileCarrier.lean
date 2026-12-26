/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileSelection
public import GsqgSingular.CarrierStripClock
public import GsqgSingular.CarrierStripPhysical

@[expose] public section

/-!
# The actual carrier and leading pair

The clock is the physical interval. Its exponential starts at the
suppressed amplitude and reaches L^(-78) at the final time.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open GraphLevel GraphLevel.ErrorMode Horizontal
open Horizontal.KernelData (Strip Hermitian)

variable {L e f B : ℝ} {m n N p : ℕ} {hN : 0 < N}
  {W : Weights (Time.J (FirstStretch.time L))} {D : Family e m}
  {φ : ℝ → ℝ} {u : ℝ → ℂ} {a : Path} {Z : Carrier.Coeff}

def carrierAmplitude (L f : ℝ) :=
  Carrier.Lift.exponential (FirstStretch.time L) (f*((L⁻¹)^40)) ((L⁻¹)^78)

theorem amplitude_eq (t : Time.J (FirstStretch.time L)) :
    carrierAmplitude L f t = FirstStretch.waveAt L f t := rfl

theorem amplitude_growth (h : 0 ≤ FirstStretch.time L) (f : ℝ) :
    Carrier.Lift.Grows h (f*((L⁻¹)^40)) (carrierAmplitude L f) :=
  Carrier.Lift.grows_exponential h _ _

theorem amplitude_growth_real (hL : 0 < L) (h : 0 ≤ FirstStretch.time L) (f : ℝ) :
    Carrier.Lift.Grows h (f * L^(-40:ℝ)) (carrierAmplitude L f) := by
  rw [Real.rpow_neg hL.le,show (40:ℝ) = ↑(40:ℕ) by norm_num,Real.rpow_natCast,← inv_pow]
  exact amplitude_growth h f

theorem amplitude_bound (hL : 0 < L) (hf : 0 < f) (t : Time.J (FirstStretch.time L)) :
    |carrierAmplitude L f t| ≤ FirstStretch.freq L :=
  Carrier.Lift.exponential_bound (show 0 ≤ (L⁻¹)^78 by positivity)
    (show 0 ≤ f*((L⁻¹)^40) by positivity) t

theorem carrier_lead (h : 0 ≤ FirstStretch.time L)
    (W : Weights (Time.J (FirstStretch.time L))) (m N : ℕ) (hN : 0 < N)
    {α : ℝ} (s : Carrier.Solution α e f (L^(-40:ℝ)) φ u p Z) :
    Leading h f u (Carrier.Lift.wave W (Carrier.Lift.first N hN) m
      s.regular (carrierAmplitude L f) 1) := by
  intro t ht x y hy
  exact Carrier.Lift.column_pair W (Carrier.Lift.first N hN) m s (carrierAmplitude L f)
    h ⟨t,ht⟩ x hy

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1500000

theorem of_carrier (R : D.TorusResponse W (Mixed.first N hN))
    (hL : 0 < L) (hT : 0 < FirstStretch.time L) (h : Band.Bump e φ) (hm : 5 ≤ m)
    (hq : D.q = fun y => (signedDensity φ y:ℂ))
    (hc : D.c = GraphKernel.greenConstant D.α) (hχ : D.χ = fun _ => 1)
    (hw : ∀ t, W.w t ≤ 1) (hω : ∀ t, W.ω t = f)
    (hgrid : f*D.L = 2*Real.pi*N)
    (s : Carrier.Solution D.α e f (L^(-40:ℝ)) φ u p Z)
    (A : Carrier.Region D.α e f φ)
    {hn : n+1 ≤ m} {z g : Strip W (Mixed.first N hN) e m} {H : ℕ → ℝ}
    (hB : 0 ≤ B) (hsmall : B * FirstStretch.freq L ≤ 1/32) :
    let w := Carrier.Lift.wave W (Carrier.Lift.first N hN) m s.regular (carrierAmplitude L f) p
    let v := Carrier.Lift.wave W (Carrier.Lift.first N hN) m s.regular (carrierAmplitude L f) 1
    let r := Carrier.Lift.defect (Carrier.Lift.first N hN) R.plane s A (carrierAmplitude L f)
    ‖w+z‖ ≤ B * FirstStretch.freq L → ‖g‖ ≤ B * FirstStretch.freq L →
    ‖(w+z)-v‖ ≤ B * noise L →
    Hermitian (w+z) → (∀ t, Time.OddAt (w+z) t) →
    Time.Trace hT.le (w+z) g (fun t => PeriodicYoung.potential D.α D.δ (a t)) →
    Time.Follows hT.le z (Time.scaledX hn (R.plane.L z + R.source w z g r)) →
    AtStart e (FirstStretch.time L) f H (restored hT.le (w+z)) →
    GraphData D.α L D.L D.δ f e (priceAt D.toKernelData B) (2^m) N H φ u a
      (restored hT.le (w+z)) := by
  intro w v r hu hg herr hr ho he h₂ hstart
  have h₁ := Carrier.Lift.follows (Carrier.Lift.first N hN) hn R.plane s A
    (amplitude_growth_real hL hT.le f) hω
  exact of_correction R hL hT h hm hq hc hχ hw hω hgrid hB hsmall hu hg
    (carrier_lead hT.le W m N hN s) herr hr ho he h₁ h₂ hstart

end GsqgSingular.FirstProfile
