/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FlowFrame
public import GsqgSingular.FlowLimit

@[expose] public section

/-!
# An alternative finite reduction using the horizontal column

In this reduction an early threshold crossing is already sufficient for
the compactness argument when crossings occur at arbitrarily high levels.
Only the complementary case needs a dynamical estimate. It suffices to
control the first column of the full velocity gradient evolution up to the
horizon. No estimate on the geometry of a terminal strip enters here.
-/

noncomputable section
open Set
namespace GsqgSingular
namespace Clock
open SmoothStability MovingFrame

variable {α T : ℝ} (hα : 1 < α) (hu : α ≤ 2)

/-- Only the case where the clock has remained physical requires a large
stretch. The estimate concerns the full velocity, at its actual origin. -/
def stretchUnlessThreshold (A B : ℝ) (f : Smooth) : Prop :=
  (∀ t ∈ Icc 0 T, h4 (transported hα hu B f t) ≤ B) →
    ∃ (M : ℝ → Mat) (F : Frame T M),
      (∀ r ∈ Icc 0 T, M r = fderiv ℝ (physicalVelocity hα hu B f r) 0) ∧
      ∃ a : Icc 0 T, A < F.g a

theorem compact_stretch_or_threshold (hT : 0 < T) {K : Set Smooth} (hk : IsCompact K)
    (he : ∀ f ∈ K, ∀ x, f.val (-x) = f.val x)
    (h : ∀ A : ℝ, ∃ f ∈ K, ∃ B > A, stretchUnlessThreshold hα hu (T := T) A B f) :
    ∃ f ∈ K, ∃ R ≤ T, BlowupAt α R (center f.val) := by
  refine Outer.extract (F := Smooth.val) hα hu hT (fun f _ => f.regular) fun hs => ?_
  obtain ⟨C,hC⟩ := Clock.compact_bound hα hu hk hs continuous_h4
  obtain ⟨D,hD⟩ := compact_flow_bound hα hu hT hk hs continuous_horizontalStretch
  obtain ⟨f,hf,B,hB,ht⟩ := h (max C D)
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) : h4 (transported hα hu B f t) ≤ B :=
    (hC f hf B t ht).trans ((le_max_left C D).trans hB.le)
  obtain ⟨M,F,hM,a,hg⟩ := ht hb
  have hp := (true_prefix hα hu B hT hb).2.2
  have hs' := frame_stretch hα hu hT B hp (he f hf) hb le_rfl F hM a
  exact ((le_max_right C D).trans_lt hg).not_ge
    (hs'.symm.trans_le (hD f hf B ⟨0,left_mem_Icc.mpr hT.le⟩ a))

end Clock

namespace Schauder
open SmoothStability

variable {ι : Type*} {W : ι → Window} {lo hi : ι → ℝ}

theorem family_even {f : Smooth} (hf : f ∈ family W lo hi) (x : Point) :
    f.val (-x) = f.val x := by
  have hc : IsClosed {g : Smooth | g.val (-x) = g.val x} :=
    isClosed_eq (continuous_value (-x)) (continuous_value x)
  refine closure_minimal ?_ hc hf
  rintro _ ⟨⟨s,z⟩,rfl⟩
  change (∑ i ∈ s, amplitude z i * (profile z i).val (-x)) =
    ∑ i ∈ s, amplitude z i * (profile z i).val x
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (amplitude z i * ·) ((z.1 i).property.2.1 x)

/-- No agreement between distinct truncations is assumed. The assignment
and the large-stretch estimate on its full, unretarded fixed points are
the outstanding premises for this route. -/
theorem from_frame_assignments {α T : ℝ} (hα : 1 < α) (hu : α ≤ 2) (hT : 0 < T)
    (hW : ∀ i, (W i).profiles.Nonempty) (hlo : 0 ≤ lo) (hI : lo ≤ hi)
    (hs : ∀ w, Summable (fun i => hi i * (W i).cap w))
    (stage : ∀ A : ℝ, ∃ s : Finset ι, ∃ B > A, ∃ F : Trials W lo hi → Trials W lo hi,
      (∀ i x, Continuous fun z => (profile (F z) i).val x) ∧
      (∀ i, Continuous fun z => amplitude (F z) i) ∧
      ∀ z, F z = z → Clock.stretchUnlessThreshold hα hu (T := T) A B (assembled s z)) :
    ∃ f ∈ family W lo hi, ∃ R ≤ T, BlowupAt α R (center f.val) := by
  refine Clock.compact_stretch_or_threshold hα hu hT (compact_family hlo hs)
    (fun _ hf => family_even hf) fun A => ?_
  obtain ⟨s,B,hB,F,hq,ha,hF⟩ := stage A
  obtain ⟨z,hz⟩ := trial_fixed_point hW hI F hq ha
  exact ⟨_,assembled_mem s z,B,hB,hF z hz⟩

end Schauder
end GsqgSingular
