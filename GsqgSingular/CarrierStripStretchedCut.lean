/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripExtracted
public import GsqgSingular.CarrierStripStretched

@[expose] public section

/-!
# Exact cancellation of the frozen nonlinear terms

The extraction point x determines a constant scalar η(x) for a full
operator evaluation. The left side uses the localized Fourier series
with each degree treated separately.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph PreparedYoung.Packet PacketBudget
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1700000

namespace Allowance
variable {α ε Ω B C c : ℝ} {p : ℕ} {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    {D : coefficientData} {P : LateGraph.Moving} {G : Capped.Grid} {K : ℝ}
    {m : ℕ} {hK : 0 ≤ K} {Δ : ℝ}
    {s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z}
    {H : Region α ε P.f φ}

theorem Localized.Q_eq (hl : Localized P G K m hK Δ s H C)
    (hp : 1 ≤ p) (hb : CutBound G Δ 0 m K P.base B c)
    (res : Resolves α ε P.f (P.L^(-40:ℝ)) φ)
    (hf : Band.SmoothWave ε φ (α-1) P.f (P.L^(-40:ℝ)) f)
    (hΩ : P.f ≤ Ω) (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z)
    (hsize : Entries p ε (P.L^(-40:ℝ)) Z D) (hr : P.r₀ ≤ P.L^(-78:ℝ))
    (hs : totalCost Ω Ω p D m * P.L^(-78:ℝ) ≤ 1/32)
    (T : Moving.Stretch P) (hT : ∀ t, T.lam t = P.f)
    (F : KernelData ε m) (hα : F.α = α) (hc : F.c = GraphKernel.greenConstant α)
    (hχ : F.χ = fun _ => 1) (hq : F.q = fun y => (GraphLevel.signedDensity φ y : ℂ))
    (t : P.Time) (x : ℝ) (y : domain ε) :
    Capped.observe G (ENNReal.ofReal K) P.W m t x y
      (series (P.admissible hK) Δ p (shellPath P G K m (s.potential H)) +
        cutError P G K m hK Δ s H) =
    Capped.observe G (ENNReal.ofReal K) P.W m t x y
      (T.Q F (∑ j ∈ Finset.Icc 1 p, (eta G Δ 0 x:ℂ)^j • shellPath P G K m s.regular j)) := by
  have hω (t) : T.plain.ω t ≤ Ω := (hT t).trans_le hΩ
  have ha : |eta G Δ 0 x| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := eta_range G Δ 0 x
    rwa [abs_of_nonneg h₁]
  have hu := (strip_at_scale (integers G) m s H res hp hd hsize hω (P.fpos.le.trans hΩ)
    (radius_le P hΩ) P.large (fun _ => rfl) (scaled_limit P hr ha)).2.2.trans hs
  exact (extracted_observe P G K m hK Δ H hp hb hl t x y).trans
    (Q_at_point P G K m T s H res hf F hα hc hχ hq hT hu t x y).symm

end Allowance
end GsqgSingular.Carrier.Lift
