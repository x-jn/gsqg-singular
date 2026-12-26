/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileJacobian

@[expose] public section

/-!
# Continuous dependence near the central line

No time differentiability of the profiles at the joining time is required.
The parameter space may include both the time and the trial.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open PV MovingFrame OldField EarlyKernel

variable {α d A B C E : ℝ} {f g : Field} {x : Point}
  {P : Type*} [TopologicalSpace P] {W : P → Field}

theorem on_square (hW : Continuous fun z : P × Point => W z.1 z.2) (p : P) (x : Point)
    (d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, ∀ y : Point, ‖x-y‖ ≤ d → |W q y-W p y| ≤ ε := by
  let U := Metric.closedBall x d
  let : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let F : C(P × U,ℝ) := ⟨fun z => W z.1 z.2,
    hW.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))⟩
  filter_upwards [Metric.continuousAt_iff'.mp
    (F.curry.continuous.continuousAt (x := p)) ε hε] with q hq
  intro y hy
  have hy' : y ∈ U := by
    change dist y x ≤ d
    rwa [dist_comm,dist_eq_norm]
  have h := (ContinuousMap.dist_apply_le_dist
    (f := F.curry q) (g := F.curry p) ⟨y,hy'⟩).trans hq.le
  rw [Real.dist_eq] at h
  exact h

theorem local_continuity (ha : 1 < α) (hu : α < 2) (hd : small ≤ d)
    (hw : ∀ p, Uniform A (W p)) (hc : ∀ p, Core (W p))
    (hW : Continuous fun z : P × Point => W z.1 z.2) (hx : |x.2| ≤ 13/20) :
    (Continuous fun p => Kd α d (W p) x) ∧ (Continuous fun p => jac α d (W p) x) := by
  obtain ⟨C,hC,h⟩ := local_estimates ha hu
  have hh (p : P) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ q in 𝓝 p, dist (Kd α d (W q) x) (Kd α d (W p) x) < ε ∧
        dist (jac α d (W q) x) (jac α d (W p) x) < ε := by
    have hs : 0 < ε/2/C := by positivity
    filter_upwards [on_square hW p x d hs] with q hq
    obtain ⟨hv,hj⟩ := h hd (hw q) (hw p) (hc q) (hc p) hx hs.le
    have ht : C*(ε/2/C) < ε := by rw [mul_div_cancel₀ _ hC.ne']; exact half_lt_self hε
    rw [dist_eq_norm,dist_eq_norm]
    refine ⟨(hv hq).trans_lt ht,lt_of_le_of_lt (hj ?_) ht⟩
    intro y hy
    exact (hq y hy).trans (le_mul_of_one_le_right hs.le (le_add_of_nonneg_right
      (radius_nonneg _)))
  exact ⟨continuous_iff_continuousAt.mpr fun p => Metric.continuousAt_iff'.mpr fun ε hε =>
      (hh p ε hε).mono fun q hq => hq.1,
    continuous_iff_continuousAt.mpr fun p => Metric.continuousAt_iff'.mpr fun ε hε =>
      (hh p ε hε).mono fun q hq => hq.2⟩

theorem center_continuous (ha : 1 < α) (hu : α < 2) (hd : small ≤ d)
    (hw : ∀ p, Uniform A (W p)) (hc : ∀ p, Core (W p))
    (hW : Continuous fun z : P × Point => W z.1 z.2) :
    Continuous fun p => center α d (W p) :=
  (local_continuity ha hu hd hw hc hW (x := 0) (by norm_num)).2

/-- The local comparison used in (S4). No derivative of W is required. -/
theorem center_weighted (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d A B E : ℝ} {f g : Field},
      small ≤ d → Uniform A f → Uniform B g → Core f → Core g → 0 ≤ E →
      (∀ z : Point, ‖z‖ ≤ d → |f z - g z| ≤ E*(1+|z.1|)) →
      ‖center α d f - center α d g‖ ≤ C*E := by
  obtain ⟨C,hC,h⟩ := local_estimates ha hu
  refine ⟨C,hC,fun {d A B E f g} hd hf hg hc hk hE he =>
    (h hd hf hg hc hk (x := 0) (by norm_num) hE).2 ?_⟩
  intro y hy
  rw [zero_sub,norm_neg] at hy
  rw [zero_sub,radius_neg]
  exact (he y hy).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ((norm_fst_le y).trans (norm_le_radius y))) hE)

theorem center_estimate (ha : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d A B E : ℝ} {f g : Field},
      small ≤ d → Uniform A f → Uniform B g → Core f → Core g → 0 ≤ E →
      (∀ z : Point, ‖z‖ ≤ d → |f z - g z| ≤ E) →
      ‖center α d f - center α d g‖ ≤ C*E := by
  obtain ⟨C,hC,h⟩ := center_weighted ha hu
  refine ⟨C,hC,fun {d A B E f g} hd hf hg hc hk hE he => h hd hf hg hc hk hE ?_⟩
  intro y hy
  exact (he y hy).trans (le_mul_of_one_le_right hE (le_add_of_nonneg_right (abs_nonneg _)))

end GsqgSingular.MovingProfile
end
