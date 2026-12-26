/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateGraphTerminal

@[expose] public section

/-!
# Terminal scale on the same time interval as the moving coefficients
-/

noncomputable section
open Set
namespace GsqgSingular.LateStart
open LateGraph

def frozen (P : Moving) (I : LateGraph.Range) (hf : P.f ∈ Icc I.lo I.hi) : P.Stretch where
  lam := ContinuousMap.const _ P.f
  maxScale := I.ceiling
  large := I.one_le_ceiling
  pos _ := P.fpos
  upper _ := hf.2.trans ((le_add_of_nonneg_right zero_le_one).trans I.ceiling_upper)
  lower _ := I.ceiling_lower hf.1

end GsqgSingular.LateStart
