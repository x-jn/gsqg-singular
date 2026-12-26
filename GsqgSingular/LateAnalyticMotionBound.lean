/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphMotion

@[expose] public section

/-!
# Initial allowance on a moving row
-/

noncomputable section
namespace GsqgSingular.LateAnalytic
open LateGraph

variable {L E : ℝ}

theorem motion_bound (A : Motion L E) (α : ℝ) (b c : ℕ) :
    (A.clock α b c).r₀ ≤ 1 := by
  change 1/L^78 ≤ 1
  exact div_le_self zero_le_one (one_le_pow₀ A.large)

end GsqgSingular.LateAnalytic
