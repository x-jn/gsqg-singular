/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripModes
public import GsqgSingular.CarrierStripCapped
public import GsqgSingular.CarrierStripLateError
public import GsqgSingular.LateAnalyticDefs

@[expose] public section

/-!
# Evaluation by the frozen physical graph operator

A single real multiplier a is held fixed on the whole circle. It is
raised to the homogeneous degree before applying the operator.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph PacketBudget
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1700000

namespace Allowance
variable {α ε μ Ω a : ℝ} {p j : ℕ} {Z : Coeff} {φ : ℝ → ℝ}
    {f : ℝ → ℂ} {D : coefficientData}
    (P : LateGraph.Moving) (G : Capped.Grid) (K : ℝ) (m : ℕ)

def frozenInput (hZ : ∀ j k, Regular ε (Z j k)) (p : ℕ) (a : ℝ) :=
  ∑ j ∈ Finset.Icc 1 p, (a:ℂ)^j • shellPath P G K m hZ j

variable (T : Moving.Stretch P)

theorem toPlain_input (hZ : ∀ j k, Regular ε (Z j k)) (p : ℕ) (a : ℝ) :
    T.toPlain (frozenInput P G K m hZ p a) =
      lattice G (ENNReal.ofReal K) T.plain m hZ (a • amp P) p := by
  rw [frozenInput,lattice,wave,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Capped.ext fun i => ContinuousMap.ext fun t => ?_
  rw [T.coeff_toPlain,Capped.coeff_smul,_root_.smul_apply,
    shellPath_eq,toGrid_coeff,shell_on_grid,_root_.smul_apply,smul_eq_mul,
    Complex.ofReal_mul,mul_pow,mul_smul]
  rfl

theorem scaled_limit (hr : P.r₀ ≤ P.L^(-78:ℝ)) (ha : |a| ≤ 1) (t : P.Time) :
    |(a • amp P) t| ≤ P.L^(-78:ℝ) := by
  rw [_root_.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (amp_limit P hr t)

variable (s : Solution α ε P.f μ φ f p Z) (H : Region α ε P.f φ)
    (res : Resolves α ε P.f μ φ) (hf : Band.SmoothWave ε φ (α-1) P.f μ f)
    (B : KernelData ε m) (hα : B.α = α) (hc : B.c = GraphKernel.greenConstant α)
    (hχ : B.χ = fun _ => 1) (hq : B.q = fun y => (GraphLevel.signedDensity φ y : ℂ))
    (hT : ∀ t, T.lam t = P.f)

include H res hf hα hc hχ hq hT


theorem Q_at_point
    (hu : ‖wave T.plain (integers G) m s.regular (a • amp P) p‖ ≤ 1/32)
    (t : P.Time) (x : ℝ) (y : domain ε) :
    Capped.observe G (ENNReal.ofReal K) P.W m t x y (T.Q B (frozenInput P G K m s.regular p a)) =
      (potentialChange α P.f φ p Z (a * P.r t) x y:ℂ) -
        polynomial p (line α ε P.f φ Z) (a * P.r t) x y := by
  obtain ⟨A⟩ := B.response_exists T.plain (Horizontal.first_sum G.N G.positive) T.plain_le
  let r := a • amp P
  let w := wave T.plain (integers G) m s.regular r p
  have hκ : GraphKernel.Agrees (GraphKernel.potential α (GraphKernel.greenConstant α))
      B.α B.c B.χ := by
    rw [hα,hc,hχ]
    exact GraphKernel.agrees_full _ _
  have hg := toGrid_nonlinear (ENNReal.ofReal K) A T.plain_le w hq hκ hu
    (fun t => displacement p Z (r t)) (fun t => displacement_measurable s.regular p (r t))
    (represents_wave T.plain (integers G) m r s H res hf)
  have he (i : ℤ) :
      Capped.coeff (T.Q B (frozenInput P G K m s.regular p a)) i =
        coeff (A.p.sum w) (G.freq i) := by
    rw [T.coeff_Q,toPlain_input]
    rw [lattice,hg,toGrid_coeff]
  have hω : ∀ t, T.plain.ω t = P.f := hT
  have hv := sample_apply (integers G) A s H res hf hα hc hχ hq T.plain_le hω hu t x y
  rw [KernelData.Response.apply,map_add,linear_wave (integers G) A s H hα hc hχ hq hω,
    sample_wave] at hv
  exact (observe_of_coeff _ he t x y).trans (eq_sub_iff_add_eq'.mpr hv)

end Allowance
end GsqgSingular.Carrier.Lift
