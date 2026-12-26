/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseFirst

@[expose] public section

/-!
# Rebasing a coefficient derivative, including the endpoints
-/

noncomputable section
open Set
namespace GsqgSingular.GraphLevel.ErrorMode.Time
open Horizontal Horizontal.VerticalJet

variable {S ε : ℝ} {m : ℕ}

theorem unshift_mem {r : ℝ} (hr : r ∈ J S) : r-S ∈ Icc (-S) 0 :=
  ⟨by linarith [hr.1],sub_nonpos.mpr hr.2⟩

theorem unshift_value {E : Type*} {f : J S → E} {X : ℝ → E}
    (hx : ∀ s (hs : s ∈ Icc (-S) 0), X s = f ⟨s+S,shift_mem hs⟩)
    (t : J S) : X (t-S) = f t := by
  rw [hx _ (unshift_mem t.property)]
  exact congrArg f (Subtype.ext (sub_add_cancel _ _))

theorem read_deriv_shifted (h : 0 ≤ S) {f : Curves S ε m} {X : ℝ → Jet (domain ε) m}
    (hx : ∀ s (hs : s ∈ Icc (-S) 0), X s = f ⟨s+S,shift_mem hs⟩)
    {b : Jet (domain ε) m} (t : J S) (y : domain ε)
    (hd : HasDerivWithinAt X b (Icc (-S) 0) (t-S)) :
    HasDerivWithinAt (read h y f) (coord (domain ε) m 0 b y) (J S) t := by
  have hm : MapsTo (fun r => r-S) (J S) (Icc (-S) 0) := fun _ hr => unshift_mem hr
  have d : HasDerivWithinAt (fun r => r-S) 1 (J S) t :=
    ((hasDerivAt_id' t.val).sub_const S).hasDerivWithinAt
  have he := hd.scomp t.val d hm
  rw [one_smul] at he
  let L := (coordCLM (domain ε) m 0 y).restrictScalars ℝ
  have hz := L.hasFDerivAt.comp_hasDerivWithinAt _ he
  refine hz.congr_of_mem (fun r hr => ?_) t.property
  change read h y f (⟨r,hr⟩ : J S) = L (X (r-S))
  rw [read_mem,unshift_value (f := f) hx ⟨r,hr⟩]
  rfl

end GsqgSingular.GraphLevel.ErrorMode.Time
