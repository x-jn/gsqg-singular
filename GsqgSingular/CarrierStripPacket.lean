/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripCore
public import GsqgSingular.CarrierStripModes
public import GsqgSingular.PreparedYoungPacket
public import GsqgSingular.LateProfileCarrier

@[expose] public section

/-!
# Physical identities for a localized packet

A horizontal derivative of the localized primitive contains the
localized displacement and the derivative of the cutoff. On the
central interval the latter contribution vanishes.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph PreparedYoung.Packet Filter
open YoungStrip (eval)
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1700000

namespace Allowance
variable {α ε ω μ r K Δ B c : ℝ} {m p : ℕ} {Z V : Coeff}
    {φ : ℝ → ℝ} {f : ℝ → ℂ} {P : LateGraph.Moving} {G : Capped.Grid}
    {U X : ℕ → P.Paths G K (domain ε) m} {t : P.Time}

def Evaluates (p : ℕ) (t : P.Time) (U : ℕ → P.Paths G K (domain ε) m) (V : Coeff)
    (r : ℝ) : Prop :=
  ∀ j ∈ Finset.Icc 2 p, ∀ (x : ℝ) (y : domain ε),
    eval G (ENNReal.ofReal K) P.W m x t y (U j) = (r:ℂ)^j * synth V j x y

theorem shell_evaluates (P : LateGraph.Moving) (G : Capped.Grid) (K : ℝ) (m p : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (t : P.Time) :
    Evaluates p t (shellPath P G K m hZ) Z (P.r t) :=
  fun j _ x y => shellPath_observe P G K m hZ j t x y

variable (hK : 0 ≤ K) (hb : CutBound G Δ 0 m K P.base B c)

include hb

theorem packet_series (hU : Evaluates p t U V r) (x : ℝ) (y : domain ε) :
    (eval G (ENNReal.ofReal K) P.W m x t y (series (P.admissible hK) Δ p U)).re =
      traceValue 2 p 0 V (eta G Δ 0) r (x,y) := by
  rw [eval_series _ hb,← LateProfile.Initial.tail_eval]
  apply congrArg Complex.re
  exact Finset.sum_congr rfl fun j hj => by rw [hU j hj]

variable (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ) (hω : 0 < ω) (hμ : 0 < μ)
    (hX : Evaluates p t X Z r) (hU : Evaluates p t U (prim α ε ω μ φ p Z) r)
include s H hω hμ hX hU

theorem packet_derivative (x : ℝ) (y : domain ε) :
    (eval G (ENNReal.ofReal K) P.W m x t y
      (series (P.admissible hK) Δ p X + derivativePart (P.admissible hK) Δ p U)).re =
      localizedDerivative p (prim α ε ω μ φ p Z) (eta G Δ 0) r (x,y) := by
  let a := P.admissible hK
  let L := fun w => eval G (ENNReal.ofReal K) P.W m w t y
  have hd : HasDerivAt (fun w => L w (series a Δ p U))
      (L x (series a Δ p X + derivativePart a Δ p U)) x := by
    rw [series_differentiated]
    simp only [series,map_sum]
    apply HasDerivAt.fun_sum
    intro j hj
    apply derivative_layer a hb
    simp only [hU j hj,hX j hj]
    obtain ⟨hj₂,hjp⟩ := Finset.mem_Icc.mp hj
    exact (s.primitive_derivative H hω hμ
      (Finset.mem_Icc.mpr ⟨(by omega : 1 ≤ j),hjp⟩) x y.property).const_mul _

  have he : (fun w => L w (series a Δ p U)) = fun w =>
      ∑ j ∈ Finset.Icc 2 p, (r:ℂ)^j * (eta G Δ 0 w:ℂ)^j *
        synth (prim α ε ω μ φ p Z) j w y := by
    funext w
    unfold L
    rw [eval_series _ hb]
    exact Finset.sum_congr rfl fun j hj => by rw [hU j hj]; ring
  rw [he] at hd
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hd).deriv.symm

theorem packet_center (hp : 1 ≤ p) (hΔ : 0 < Δ)
    {x : ℝ} (hx : x ∈ Icc (-Δ/8) (Δ/8)) (y : domain ε) :
    (eval G (ENNReal.ofReal K) P.W m x t y
      (series (P.admissible hK) Δ p X + derivativePart (P.admissible hK) Δ p U)).re =
      excess p Z r (x,y) := by
  have hη := PreparedYoung.local_eta hΔ hb.fits
    (show |x| ≤ Δ/8 from abs_le.mpr ⟨by linarith only [hx.1],hx.2⟩)
  rw [packet_derivative hK hb s H hω hμ hX hU]
  exact core_primitive s H hω hμ hp r hη y.property

end Allowance
end GsqgSingular.Carrier.Lift
