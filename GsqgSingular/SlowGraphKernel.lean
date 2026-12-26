/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelLinear
public import GsqgSingular.SlowGraphBracket

@[expose] public section

/-!
# A fixed paired bump and the moving cut-off radius

Only the horizontal cutoff depends on the large scale in the estimates.
The two-dimensional physical kernel agrees with it on the displacement
range, with no error from the vertical cutoff.
-/

noncomputable section
namespace GsqgSingular.SlowGraph
open Horizontal

structure Profile (α ε : ℝ) (m : ℕ) where
  φ : ℝ → ℝ
  ρ : ℝ → ℝ
  bump : Band.Bump ε φ
  even : Function.Even ρ
  measurable : Measurable ρ
  bound : ∀ r, |ρ r| ≤ 1
  plateau : ∀ t, |t| ≤ 1/2 → ρ t = 1
  lower : 1 < α
  upper : α < 2
  positive : 0 < ε
  small : ε ≤ 1/10
  order : 0 < m

namespace Profile

variable {α ε : ℝ} {m : ℕ} (P : Profile α ε m)

def kernel (d : ℝ) : KernelData ε m where
  α := α
  c := GraphKernel.greenConstant α
  Q := (GraphKernel.signed_profileJet P.bump m).choose
  χ r := P.ρ (r/d)
  q t := GraphLevel.signedDensity P.φ t
  ha := P.lower
  hb := P.upper
  hc := (GraphKernel.greenConstant_pos P.lower P.upper).le
  small := P.positive
  upper := P.small
  order := P.order
  cutoff := P.measurable.comp (measurable_id.div_const d)
  bound _ := P.bound _
  weight := (GraphKernel.signed_profileJet P.bump m).choose_spec

def physical (d : ℝ) :=
  GraphKernel.cutoff P.ρ d α (GraphKernel.greenConstant α)

def fixedCost := (P.kernel 1).cost * Clock.geometric m

theorem fixedCost_nonneg : 0 ≤ P.fixedCost :=
  mul_nonneg (P.kernel 1).cost_nonneg (Clock.geometric_nonneg _)

theorem cost_eq (d : ℝ) : (P.kernel d).cost * Clock.geometric m = P.fixedCost := rfl

theorem kernel_spec {d : ℝ} (hd : 8 ≤ d) :
    Clock.Kernel (P.kernel d) (P.physical d) (GraphLevel.signedDensity P.φ) :=
  ⟨rfl, GraphKernel.agrees_cutoff _ _ P.plateau hd,
   GraphLevel.signedDensity_odd P.φ, symmetric_cutoff P.even _ _ _⟩

end Profile
end GsqgSingular.SlowGraph
