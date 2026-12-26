/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphTracked
public import GsqgSingular.LateGraphParametric

@[expose] public section

/-!
# Parameter continuity for both physical operators
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.LateGraph.Motion
open Horizontal VerticalJet Capped Propagator Hyperplane LateIteration

variable {L E α ε Q K a : ℝ} {m : ℕ} {φ χ : ℝ → ℝ}
  {Z : Type*} [TopologicalSpace Z] {D : Z → Motion L E} {G : Grid}

namespace Parametric
variable (h : Parametric D a)

include h

variable (w : StripProfile α ε φ) (hm : 0 < m)
  (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (b c : ℕ)

theorem cost_local (z : Z) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ y in 𝓝 z, ((D y).full w hm hp b c).cost ≤ C := by
  let W := Moving.Stretch.data w hm hp
  let f := fun y => ((D y).stretch α b c).oneCost m W.cost +
    (2^(m+1)-1) * ((scaleQ L)^⌈E⌉₊ * ‖w.heightJet m‖)
  have he (y : Z) : ((D y).full w hm hp b c).cost ≤ f y :=
    (((D y).stretch α b c).cost_bound w hm hp (D y).shearPath).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (D y).shear_bound (norm_nonneg _))
        (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m+1)))))
  have hv : Continuous fun y => ((D y).stretch α b c).maxScale :=
    continuous_const.add (h.freq_continuous.inv₀ (fun y => (D y).freq.ne'))
  have hc : Continuous f :=
    (((hv.pow _).mul continuous_const).mul (hv.pow _)).add continuous_const
  have hh : f z < f z + 1 := lt_add_one _
  refine ⟨f z + 1,(((D z).full w hm hp b c).nonneg.trans (he z)).trans hh.le,?_⟩
  exact ((hc.tendsto z).eventually (ge_mem_nhds hh)).mono fun y hy => (he y).trans hy

variable {u : ∀ z, ((D z).clock α b c).Paths G K (domain ε) m}

theorem full_tracked (hu : Tracked (Icc a 0) u) :
    Tracked (Icc a 0) (fun z => ((D z).full w hm hp b c).act G K (u z)) :=
  Moving.Stretch.tracked_operator (P := fun z => (D z).clock α b c)
    (S := fun z => (D z).stretch α b c)
    (B := fun z => Moving.shear w m (P := (D z).clock α b c) (D z).shearPath)
    (Moving.Stretch.data w hm hp).full
    (h.scale_continuous α b c) (h.shear_continuous w m b c) (h.cost_local w hm hp b c) hu

theorem cut_tracked (hχ : GraphKernel.Window χ) (d : ℝ) (hu : Tracked (Icc a 0) u) :
    Tracked (Icc a 0) (fun z => ((D z).cut w hm hp b c hχ d).act G K (u z)) := by
  refine Moving.Stretch.tracked_operator (P := fun z => (D z).clock α b c)
    (S := fun z => (D z).stretch α b c)
    (B := fun z => Moving.shear w m (P := (D z).clock α b c) (D z).shearPath)
    (Moving.Stretch.finiteKernel (Moving.Stretch.data w hm hp) hχ d)
    (h.scale_continuous α b c) (h.shear_continuous w m b c) ?_ hu
  intro z
  obtain ⟨C,hC,hcost⟩ := h.cost_local w hm hp b c z
  refine ⟨C,hC,?_⟩
  filter_upwards [hcost] with y hy
  exact (((D y).stretch α b c).same_cost w hm hp (D y).shearPath hχ d).trans_le hy

end Parametric
end GsqgSingular.LateGraph.Motion
