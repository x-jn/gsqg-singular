/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FlowCriterion
public import GsqgSingular.SchauderReduction

@[expose] public section

/-!
# Tests using finite trials

The observables are continuous at each fixed threshold. The results here
are criteria, leaving an unboundedness estimate to be proved.
-/

noncomputable section
open Set
namespace GsqgSingular
namespace TorusFlow
open SmoothStability

def derivativeCell : C(Smooth × Smooth, C(cell, ℝ)) := by
  have hc : Continuous (fun z : (Smooth × Smooth) × cell => fderiv ℝ (vector z.1) z.2.val) :=
    (family_vector (P := Smooth × Smooth) continuous_id).deriv.continuous.comp
      (continuous_fst.prodMk continuous_snd.subtypeVal)
  exact ContinuousMap.curry ⟨_, hc.norm⟩

theorem translate_dist (D : Smooth × Smooth) (x y : Point) :
    dist (translate D x) (translate D y) ≤ (1 + ‖derivativeCell D‖) * dist x y := by
  have hm (z : Point) : ‖fderiv ℝ (vector D) z‖ ≤ ‖derivativeCell D‖ := by
    have hp : Periodic (vector D) :=
      fun w k => Prod.ext (D.1.regular.2 w k) (D.2.regular.2 w k)
    obtain ⟨w,hw,k,rfl⟩ := Quotient.exists_cell z
    rw [Quotient.periodic_fderiv hp]
    have he := (derivativeCell D).norm_coe_le_norm ⟨w,hw⟩
    change ‖‖fderiv ℝ (vector D) w‖‖ ≤ _ at he
    rwa [norm_norm] at he
  have hd : Differentiable ℝ (vector D) :=
    (D.1.regular.1.prodMk D.2.regular.1).differentiable (by simp)
  have he := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (fun z _ => hm z) (mem_univ y) (mem_univ x)
  rw [dist_eq_norm, dist_eq_norm, translate, translate, add_sub_add_comm, add_mul, one_mul]
  exact (norm_add_le _ _).trans (add_le_add le_rfl he)

end TorusFlow

namespace Clock
open SmoothStability TorusFlow

/-- An arbitrarily large ratio of distances along any two characteristics
inside a compact family forces a true singularity in the centered family.
Both directions in time and all finite thresholds are allowed. -/
theorem compact_stretch {α T : ℝ} (hα : 1 < α) (hu : α ≤ 2) (hT : 0 < T)
    {K : Set Smooth} (hk : IsCompact K)
    (h : ∀ M : ℝ, ∃ f ∈ K, ∃ B : ℝ, ∃ a b : Icc 0 T, ∃ x y,
      M * dist x y < dist (clockFlow hα hu B hT f a b x) (clockFlow hα hu B hT f a b y)) :
    ∃ f ∈ K, ∃ R ≤ T, BlowupAt α R (center f.val) := by
  have hn := derivativeCell.continuous.norm
  refine compact_flow_failure hα hu hT hk (Φ := fun D => 1 + ‖derivativeCell D‖)
    (continuous_const.add hn) fun M => ?_
  obtain ⟨f,hf,B,a,b,x,y,hg⟩ := h M
  have he := translate_dist (displacementHistory hα hu B hT f (a,b)) x y
  rw [translate, translate, displacementHistory_eq, displacementHistory_eq] at he
  exact ⟨f,hf,B,a,b,lt_of_mul_lt_mul_right (hg.trans_le he) _root_.dist_nonneg⟩

end Clock

namespace Schauder
open SmoothStability

variable {ι : Type*} {W : ι → Window} {lo hi : ι → ℝ}
  {α T : ℝ} (hα : 1 < α) (hu : α ≤ 2) (hT : 0 < T)

/-- An inverse-label map at the fixed terminal clock reading gives an
exact test on finite superpositions alone, without assuming a surviving
trial or knowing the limiting datum in advance. -/
theorem finite_third_iff (hv : α < 2) (hlo : 0 ≤ lo)
    (hs : ∀ w, Summable (fun i => hi i * (W i).cap w)) :
    (∀ M : ℝ, ∃ s : Finset ι, ∃ z : Trials W lo hi, ∃ B : ℝ,
      M < TorusFlow.thirdNorm (Clock.terminalBack hα hv.le hT B (assembled s z))) ↔
      ∃ f ∈ family W lo hi, ∃ R ≤ T, BlowupAt α R (center f.val) := by
  rw [← Clock.terminal_third_iff hα hT hv (compact_family hlo hs)]
  constructor
  · intro h M
    obtain ⟨s,z,B,hB⟩ := h M
    exact ⟨_,assembled_mem s z,B,hB⟩
  · intro h M
    obtain ⟨f,hf,B,hB⟩ := h M
    let A := {g : Smooth | M < TorusFlow.thirdNorm (Clock.terminalBack hα hv.le hT B g)}
    have ho : IsOpen A := isOpen_lt continuous_const
      (TorusFlow.continuous_thirdNorm.comp (Clock.terminalBack hα hv.le hT B).continuous)
    obtain ⟨_,ha,⟨s,z⟩,rfl⟩ := mem_closure_iff.mp hf A ho hB
    exact ⟨s,z,B,ha⟩

/-- The dynamical estimate is deliberately an explicit premise. A large
stretch at every fixed point of a continuous finite update suffices. -/
theorem from_stretch_assignments (hW : ∀ i, (W i).profiles.Nonempty) (hlo : 0 ≤ lo)
    (hI : lo ≤ hi) (hs : ∀ w, Summable (fun i => hi i * (W i).cap w))
    (stage : ∀ M : ℝ, ∃ s : Finset ι, ∃ F : C(Trials W lo hi, Trials W lo hi),
      ∀ z, F z = z → ∃ B : ℝ, ∃ a b : Icc 0 T, ∃ x y,
      M * dist x y <
        dist (Clock.clockFlow hα hu B hT (assembled s z) a b x)
          (Clock.clockFlow hα hu B hT (assembled s z) a b y)) :
    ∃ f ∈ family W lo hi, ∃ R ≤ T, BlowupAt α R (center f.val) := by
  refine Clock.compact_stretch hα hu hT (compact_family hlo hs) fun M => ?_
  obtain ⟨s,F,hF⟩ := stage M
  obtain ⟨z,hz⟩ := trial_fixed_point hW hI F
    (fun i x => ((continuous_value x).comp (continuous_profile i)).comp F.continuous)
    (fun i => (continuous_amplitude i).comp F.continuous)
  exact ⟨_,assembled_mem s z,hF z hz⟩

end Schauder
end GsqgSingular
