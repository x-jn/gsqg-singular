/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripFrozen
public import GsqgSingular.CarrierStripModeSource
public import GsqgSingular.LateGraphOperator

@[expose] public section

/-!
# Agreement with the moving diagram's frozen operator

Here the horizontal frequency is held at its terminal value f, and
the exterior shear at zero. The time-dependent coefficients are not
frozen. The identity therefore applies to the actual growing path.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph Propagator
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000

namespace Allowance
variable {α ε μ Q R : ℝ} {p m : ℕ} {φ : ℝ → ℝ} {Z : Coeff} {f : ℝ → ℂ}
    (P : LateGraph.Moving) (G : Capped.Grid) (K : ℝ)

def staticStretch : Moving.Stretch P where
  lam := ContinuousMap.const _ P.f
  maxScale := max 1 (max P.f P.f⁻¹)
  large := le_max_left _ _
  pos _ := P.fpos
  upper _ := (le_max_left _ _).trans (le_max_right _ _)
  lower _ := (inv_mul_cancel₀ P.fpos.ne').symm.trans_le (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) P.fpos.le)

theorem static_bound (hR : 1 ≤ R) (hω : P.f ≤ R) (hω' : P.f⁻¹ ≤ R) :
    (staticStretch P).maxScale ≤ R := max_le hR (max_le hω hω')

variable (s : Solution α ε P.f μ φ f p Z) (H : Region α ε P.f φ)
    (w : StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)

theorem diagonal (S : Moving.Stretch P) (hω : ∀ t, S.lam t = P.f) :
    (S.full w hm hp 0).act G K (tailPath P G K m s.regular p) =
      tailPath P G K m (s.line_regular H) p := by
  refine Capped.ext fun i => ContinuousMap.ext fun t => ?_
  obtain ⟨hp',hd⟩ := domain_geometry H.small H.upper
  apply coord_zero_injective _ m hp' hd
  refine ContinuousMap.ext fun y => ?_
  rw [Moving.Diagonal.coefficient,S.full_apply w hm hp 0,
    frozen_linear_entry P G K s H hm i t y,hω]
  simp

theorem shell_diagonal (T : Moving.Stretch P) (hω : ∀ t, T.lam t = P.f) (j : ℕ) :
    (T.full w hm hp 0).act G K (shellPath P G K m s.regular j) =
      shellPath P G K m (s.line_regular H) j := by
  refine Capped.ext fun i => ContinuousMap.ext fun t => ?_
  obtain ⟨hp',hd⟩ := domain_geometry H.small H.upper
  apply coord_zero_injective _ m hp' hd
  refine ContinuousMap.ext fun y => ?_
  rw [Moving.Diagonal.coefficient,T.full_apply w hm hp 0,
    shell_linear_entry P G K m s H j hm i t y,hω]
  simp

theorem static_split (h : P.r₀ ≤ 1) (e : Strip (square P) G.measure ε m) :
    tailPath P G K m (s.bundle_regular H) p =
      ((staticStretch P).full w hm hp 0).act G K (tailPath P G K m s.regular p) +
        (fullNonlinear P G K s H h e - path P G K ε m h e) := by
  rw [diagonal P G K s H w hm hp (staticStretch P) (fun _ => rfl)]
  exact source_split P G K s H h e

end Allowance
end GsqgSingular.Carrier.Lift
