/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseTransport

@[expose] public section

/-!
# Infinitesimal generator of the lifted periodic graph equation

Projecting away the constant frequency after evaluation does not affect
the evolution. The derivative at the flat profile acts mode by mode.
-/

noncomputable section
open MeasureTheory
namespace GsqgSingular.GraphLevel.ErrorMode
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Horizontal.KernelData (Strip)

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] {m n : ℕ} {ε : ℝ}
    {μ : Measure ℝ} {W : Weights T}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 900000

theorem diff_project (hn : n+1 ≤ m) (u : Strip W μ ε m) :
    let M := (W.diff (domain ε) (by omega : 0+n+1 ≤ m)).map μ
    M (project u) = M u := by
  intro M
  apply eq_of_coeff_ae
  filter_upwards [diff_coeff (by omega : 0+n+1 ≤ m) (project u),
    diff_coeff (by omega : 0+n+1 ≤ m) u,project_coeff u] with k h₁ h₂ hk
  apply ContinuousMap.ext
  intro t
  refine (h₁ t).trans (Eq.trans ?_ (h₂ t).symm)
  by_cases h : k = 0
  · simp [h]
  · rw [hk,Mixed.nonzero_apply _ h]

namespace Family.TorusResponse

variable [FirstCountableTopology T] {D : Family ε m} (R : D.TorusResponse W μ)

theorem transport_project (hn : n+1 ≤ m) (u : Strip W μ ε m) :
    (W.diff (domain ε) (by omega : 0+n+1 ≤ m)).map μ (project (R.apply u)) =
      R.transport hn u := diff_project hn _

def generator (hn : n+1 ≤ m) : Strip W μ ε m →L[ℂ] Strip W μ ε n :=
  ((W.diff (domain ε) (by omega : 0+n+1 ≤ m)).map μ).comp R.linear

theorem transport_derivative_zero (hn : n+1 ≤ m) :
    HasFDerivAt (R.transport hn) (R.generator hn) 0 :=
  ((W.diff (domain ε) (by omega : 0+n+1 ≤ m)).map μ).hasFDerivAt.comp 0 R.derivative_zero

/-- The generator at the flat graph, including its zero mode. -/
theorem generator_coeff (hn : n+1 ≤ m) {φ : ℝ → ℝ}
    (hφ : Band.Bump ε φ) (hc : D.c = GraphKernel.greenConstant D.α)
    (hχ : D.χ = fun _ => 1) (hq : D.q = fun y => (signedDensity φ y : ℂ))
    (u : Strip W μ ε m) :
    ∀ᵐ k ∂μ, ∀ (t : T) (y : domain ε),
      let a := value 0 (atTime u t k)
      let b := fun z => (signedDensity φ z : ℂ) * a z
      coord (domain ε) n 0 (coeff (R.generator hn u) k t) y =
        Complex.I * ↑(W.ω t*k) * (-periodicShear D.α D.L D.δ φ y * a y +
          periodicBlockIntegral D.α D.L D.δ (W.ω t*k) y b) := by
  filter_upwards [R.frozen hφ hc hχ hq u,diff_coeff (by omega : 0+n+1 ≤ m) (R.linear u)]
    with k hf hd
  intro t y a b
  have hl : coord (domain ε) m 0 (coeff (R.linear u) k t) y =
      -periodicShear D.α D.L D.δ φ y * a y +
        periodicBlockIntegral D.α D.L D.δ (W.ω t*k) y b := hf t y
  rw [← hl,generator,ContinuousLinearMap.comp_apply,hd t,pow_one,map_smul,
    smul_apply,coord_derivativeCLM,mul_comm k,mul_comm Complex.I]
  rfl

end Family.TorusResponse
end GsqgSingular.GraphLevel.ErrorMode
