/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileContinuous
public import GsqgSingular.PeriodicYoungPhysical

@[expose] public section

/-!
# The physical exterior stream as a continuous smooth-valued map

Uniform L¹ dependence of the younger cells in the trial variable
and pointwise L¹ continuity in time suffice. No derivative of the
cropped younger scalar is used.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter SmoothStability
open scoped ContDiff Topology

variable {X : Type*} [TopologicalSpace X] {α δ T : ℝ} {a : X → Path}

theorem jet_difference (f g : Smooth) (w : List Bool) (x : cell) :
    ‖jet w f x - jet w g x‖ ≤
      ‖iteratedFDeriv ℝ w.length f.val x.val - iteratedFDeriv ℝ w.length g.val x.val‖ := by
  have h := jet_bound (Spatial.sum f (Spatial.neg g)) w x
  rw [Spatial.jet_sum,Spatial.jet_neg] at h
  change ‖jet w f x + -jet w g x‖ ≤ _ at h
  rw [← sub_eq_add_neg] at h
  refine h.trans_eq ?_
  change ‖iteratedFDeriv ℝ w.length (f.val - g.val) x.val‖ = _
  rw [iteratedFDeriv_sub_apply (f.regular.1.of_le (by simp)).contDiffAt
    (g.regular.1.of_le (by simp)).contDiffAt]

theorem smooth_of_spatial {F : X → Smooth}
    (hc : ∀ p : X, ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝 p, ∀ z,
      ‖iteratedFDeriv ℝ n (F q).val z - iteratedFDeriv ℝ n (F p).val z‖ < ε) :
    Continuous F := by
  apply continuous_iff_jet.mpr
  intro w
  refine continuous_iff_continuousAt.mpr fun p => Metric.continuousAt_iff'.mpr ?_
  intro ε hε
  filter_upwards [hc p w.length (ε/2) (half_pos hε)] with q hq
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply (ContinuousMap.norm_le _ (half_pos hε).le).mpr
  intro x
  exact (jet_difference (F q) (F p) w x).trans (hq x).le


def exteriorField (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hi : TrialYoung.UniformL1 T a) (p : X × Icc (0:ℝ) T) : Smooth :=
  ⟨PeriodicYoung.stream α δ (a p.1 p.2),PeriodicYoung.stream_smooth ha hu hδ hd
    (hi.1 _ _ p.2.property).integrableOn,PeriodicYoung.stream_periodic ha hu δ _⟩

theorem exterior_continuous (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hi : TrialYoung.UniformL1 T a) :
    Continuous (exteriorField ha hu hδ hd hi) := by
  apply smooth_of_spatial
  intro p n ε hε
  have h₁ : Tendsto Prod.fst (𝓝 p) (𝓝 p.1) := continuous_fst.tendsto p
  have h₂ : Tendsto Prod.snd (𝓝 p) (𝓝 p.2) := continuous_snd.tendsto p
  filter_upwards [h₁.eventually (PeriodicYoung.stream_trial ha hu hδ hd hi n p.1
    (ε/2) (half_pos hε)),h₂.eventually (PeriodicYoung.stream_time ha hu hδ hd hi n
      p.1 p.2 (ε/2) (half_pos hε))] with q hq ht z
  exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    ((add_lt_add (hq q.2 q.2.property z) (ht z)).trans_eq (add_halves ε))

end GsqgSingular.FirstProfile
