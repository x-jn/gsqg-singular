/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripModeSource
public import GsqgSingular.CarrierStripCutResult

@[expose] public section

/-!
# Reassembly after extracting the cutoff powers

The scalar cutoff is evaluated at the output point and held fixed
inside the potential integral. Commuting it through the kernel
requires a separate estimate.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph PreparedYoung.Packet
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000

namespace Allowance
variable {α ε μ B c C : ℝ} {p : ℕ} {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    (P : LateGraph.Moving) (G : Capped.Grid) (K : ℝ) (m : ℕ)
    (hK : 0 ≤ K) (Δ : ℝ) (s : Solution α ε P.f μ φ f p Z) (H : Region α ε P.f φ)

theorem layer_distrib (u v : P.Paths G K (domain ε) m) (j : ℕ) :
    layer (P.admissible hK) Δ j (u+v) =
      layer (P.admissible hK) Δ j u + layer (P.admissible hK) Δ j v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [layer_succ,layer_succ,layer_succ,ih]
    exact map_add _ _ _

def extracted :=
  series (P.admissible hK) Δ p (shellPath P G K m (s.potential H)) +
    cutError P G K m hK Δ s H

theorem extracted_split :
    series (P.admissible hK) Δ p (shellPath P G K m (s.bundle_regular H)) =
      series (P.admissible hK) Δ p (shellPath P G K m (s.line_regular H)) +
        (extracted P G K m hK Δ s H - cutError P G K m hK Δ s H) := by
  rw [extracted,add_sub_cancel_right]
  unfold series
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shell_bundle P G K m s H j]
  exact layer_distrib P G K m hK Δ _ _ j


theorem extracted_observe {s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z}
    (hp : 1 ≤ p) (hb : CutBound G Δ 0 m K P.base B c)
    (hl : Localized P G K m hK Δ s H C) (t : P.Time) (x : ℝ) (y : domain ε) :
    Capped.observe G (ENNReal.ofReal K) P.W m t x y (extracted P G K m hK Δ s H) =
      (potentialChange α P.f φ p Z (eta G Δ 0 x * P.r t) x y:ℂ) -
        polynomial p (line α ε P.f φ Z) (eta G Δ 0 x * P.r t) x y := by
  have hz : polynomial 1 (form α ε P.f φ p Z) (eta G Δ 0 x * P.r t) x y = 0 := by
    simp [polynomial,synth,form_low (by decide : 1 < 2)]
  rw [extracted,map_add,series_shell_observe P hK hb _ p hp,hz,sub_zero,
    hl.2.2.2 t x y,bundle,polynomial_add]
  abel

end Allowance
end GsqgSingular.Carrier.Lift
