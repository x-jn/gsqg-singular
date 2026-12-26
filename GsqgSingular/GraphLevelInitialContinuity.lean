/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelConvergence
public import GsqgSingular.FirstProfileContinuous
public import GsqgSingular.FirstProfileUniform

@[expose] public section

/-!
# Smooth dependence of initial spatial derivatives in the uniform topology
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.GraphLevel.Estimates

variable {e S l : ℝ} {X : Type*} [TopologicalSpace X]
    {Z : X → Event → ℝ} {B : ℕ → ℝ}

/-- At fixed scales the uniform higher bounds and continuity of the
initial values give continuity of all spatial derivatives at the start. -/
theorem initial_continuous (he : 0 < e) (hS : 0 ≤ S)
    (hb : ∀ a, FirstProfile.AtStart e S l B (Z a))
    (hc : FirstProfile.UniformGraph e S Z)
    (m : ℕ) (a : X) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ b in 𝓝 a, Bounded (domain e) m d
      (rescale (Z b) (-S) l - rescale (Z a) (-S) l) := by
  refine Bounded.continuous (f := fun b => rescale (Z b) (-S) l) he (fun b => hb b m) ?_ a d hd
  intro b r hr
  let t : Icc (0:ℝ) S := ⟨0,left_mem_Icc.mpr hS⟩
  have ht : Continuous (fun c : X => (c,t)) := continuous_id.prodMk continuous_const
  filter_upwards [(ht.tendsto b).eventually (hc (b,t) r hr)] with c hc'
  intro p hp
  simpa only [t,zero_sub,rescale,Real.norm_eq_abs] using hc' (l*p.1) p.2 hp.2

end GsqgSingular.GraphLevel.Estimates
