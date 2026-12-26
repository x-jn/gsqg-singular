/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartTail
public import GsqgSingular.CarrierStripMasses
public import GsqgSingular.CarrierStripDiagonal

@[expose] public section

/-!
# Homogeneous coefficients and the frozen diagonal on the actual grid
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open Carrier Carrier.Lift Carrier.Lift.Allowance
open Propagator (StripProfile signedProfile)

variable {P : Moving} {G : Grid} {K α ε Q R J W C e δ θ : ℝ} {φ : ℝ → ℝ} {m p : ℕ}
    {Z : Coeff} {f : ℝ → ℂ}
    (s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z) (r : Region α ε P.f φ)

theorem actual_shells (h : Margins P R J e δ θ)
    (hc : 0 ≤ C) (hC : C ≤ J) (hR : J^2 ≤ R) (hL : P.L^2 = J) (hr : P.r₀ = 1/P.L^78)
    (hs : Masses P G K m W s r C) :
    ShellSizes P p W R J (shellPath P G K m s.regular)
      (shellPath P G K m (s.prim_regular r)) := by
  obtain ⟨hi,hj,hi',hj',hd⟩ := hs
  have ht : C * P.L^2 ≤ J^2 := by
    rw [hL,sq]
    exact mul_le_mul_of_nonneg_right hC h.late.pos.le
  refine ⟨hi.trans (hC.trans h.nested),hj.trans hC,hi'.trans ?_,hj'.trans ?_,hd.trans ?_⟩
  · rw [mul_comm C,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ht.trans hR) P.re_pos.le
  · rw [mul_comm C,mul_assoc]
    exact mul_le_mul_of_nonneg_left ht P.rpos.le
  · rw [hr,mul_assoc,div_mul_eq_mul_div,one_mul]
    have hh := pow_le_pow_right₀ P.large (show 40 ≤ 78 by decide)
    refine le_trans ?_ (hC.trans h.nested)
    exact mul_le_of_le_one_right hc ((div_le_one (pow_pos P.Lpos _)).mpr hh)

theorem actual_bundle (w : StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (T : P.Stretch) (hT : ∀ t, T.lam t = P.f) (j : ℕ) :
    shellPath P G K m (s.bundle_regular r) j =
      (T.full w hm hp 0).act G K (shellPath P G K m s.regular j) +
        shellPath P G K m (s.potential r) j := by
  rw [shell_diagonal P G K s r w hm hp T hT]
  exact shell_bundle P G K m s r j

end GsqgSingular.LateStart
