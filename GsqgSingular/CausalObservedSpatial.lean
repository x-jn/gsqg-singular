/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedDifferentiable
public import GsqgSingular.CausalObservedMoments

@[expose] public section

/-!
# Strong continuity of the spatial gradient
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Real ContDiff

namespace GsqgSingular.Causal.Observed.EndMap

open StrictPeak

local instance : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩

variable {α b P p M t : ℝ} {A B : ℝ → ℝ} {f z : Field} {χ : Path} {v : Velocity} {x : Point}

theorem off_lattice (hx : x ∈ cell) (hn : x ≠ 0) : x ∉ range lattice := by
  intro h
  exact hn (norm_eq_zero.mp ((projection_norm hx).symm.trans
    (by rw [(Quotient.project_zero_iff x).mpr h,norm_zero])))

theorem velocity_regular (o : Outcome α P f χ v z M A B) (ht : t ∈ Ico 0 P) :
    ContDiff ℝ 1 (v t) := by
  obtain ⟨s,hs,hs'⟩ := exists_between ht.2
  exact EnergyUnique.velocity_slice (solved o ⟨ht.1.trans_lt hs,hs'⟩) ⟨ht.1,hs.le⟩

theorem terminal_regular (o : Outcome α P f χ v z M A B)
    (h : Curvature P v) (hx : x ∉ range lattice) :
    ∃ r > 0, (∀ y ∈ ball x r, DifferentiableAt ℝ (v P) y) ∧
      ContinuousOn (fderiv ℝ (v P)) (ball x r) ∧
      TendstoUniformlyOn (fun t => fderiv ℝ (v t)) (fderiv ℝ (v P)) (𝓝[<] P) (ball x r) := by
  obtain ⟨r,hr,hd,hg⟩ := h.gradient o.blowup.2.1 o.velocity.2.2.2.2.2.2.1
    (fun _ ht => (velocity_regular o ht).differentiable one_ne_zero) hx
  refine ⟨r,hr,hd,hg.continuousOn (Eventually.frequently ?_),hg⟩
  filter_upwards [Ico_mem_nhdsLT o.blowup.2.1] with t ht
  exact ((velocity_regular o ht).continuous_fderiv one_ne_zero).continuousOn

theorem temporal_gradient (o : Outcome α P f χ v z M A B)
    (h : Curvature P v) (hx : x ∉ range lattice) :
    ContinuousOn (fun t => fderiv ℝ (v t) x) (Icc 0 P) := by
  intro t ht
  rcases ht.2.eq_or_lt with rfl|h'
  · have hl := (h.at_point o.blowup.2.1 o.velocity.2.2.2.2.2.2.1
      (fun _ ht => (velocity_regular o ht).differentiable one_ne_zero) hx).2
    have hh : ContinuousWithinAt (fun s => fderiv ℝ (v s) x) (Iio t) t := hl
    exact hh.insert.mono (by rw [insert_Iio]; exact Icc_subset_Iic_self)
  obtain ⟨s,hs,hs'⟩ := exists_between h'
  have hc : ContinuousOn (fun t => fderiv ℝ (v t) x) (Icc 0 s) :=
    (TorusFlow.of_solves (solved o ⟨ht.1.trans_lt hs,hs'⟩)).derivative.comp
      (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h,trivial⟩)
  apply (hc t ⟨ht.1,hs.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)] with y hy h
  exact ⟨hy.1,le_of_lt h⟩

theorem gradient_continuity (hb : 0 < b) (o : Outcome α P f χ v z M A B)
    (h : Curvature P v) (he : Envelope b P v) (hp : 0 < p) (ht : t ∈ Icc 0 P) :
    (∀ s ∈ Icc 0 P, IntegrableOn
      (fun x => ‖fderiv ℝ (v s) x - fderiv ℝ (v t) x‖ ^ p) cell) ∧
    Tendsto (fun s => ∫ x in cell, ‖fderiv ℝ (v s) x - fderiv ℝ (v t) x‖ ^ p)
      (𝓝[Icc 0 P] t) (𝓝 0) := by
  obtain ⟨K,hK,E,_,hh⟩ := moments hb he o.blowup.2.1 o.velocity.2.2.2.2.2.2.1
  let F := fun s x => ‖fderiv ℝ (v s) x - fderiv ℝ (v t) x‖ ^ p
  let W := fun x => (2:ℝ) ^ p * momentBound b K E p x
  have hi : IntegrableOn W cell := (momentBound_integrable hb K E p).const_mul _
  have hm (s) : AEStronglyMeasurable (F s) (volume.restrict cell) :=
    (((measurable_fderiv ℝ (v s)).sub (measurable_fderiv ℝ (v t))).norm.pow_const p).aestronglyMeasurable
  have hw (s) (hs : s ∈ Icc 0 P) : ∀ᵐ x ∂volume.restrict cell, ‖F s x‖ ≤ W x := by
    filter_upwards [ae_restrict_mem (show MeasurableSet cell from measurableSet_Icc),
      ae_restrict_of_ae almost_nonzero] with x hx hn
    unfold F W
    let m := max ‖fderiv ℝ (v s) x‖ ‖fderiv ℝ (v t) x‖
    have hm' : m ^ p ≤ momentBound b K E p x := by
      rcases le_total ‖fderiv ℝ (v s) x‖ ‖fderiv ℝ (v t) x‖ with hl|hl
      · rw [show m = _ from max_eq_right hl]
        exact hh p hp _ ht x hx hn
      rw [show m = _ from max_eq_left hl]
      exact hh p hp _ hs x hx hn
    have hm₀ : 0 ≤ m := (norm_nonneg _).trans (le_max_left _ _)
    have h' : ‖fderiv ℝ (v s) x - fderiv ℝ (v t) x‖ ≤ 2*m :=
      (norm_sub_le _ _).trans ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq
        (two_mul m).symm)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    refine (Real.rpow_le_rpow (norm_nonneg _) h' hp.le).trans ?_
    rw [Real.mul_rpow zero_le_two hm₀]
    exact mul_le_mul_of_nonneg_left hm' (Real.rpow_nonneg zero_le_two _)
  refine ⟨fun s hs => hi.mono' (hm s) (hw s hs),?_⟩
  have hlim : ∀ᵐ x ∂volume.restrict cell, Tendsto (fun s => F s x) (𝓝[Icc 0 P] t) (𝓝 0) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet cell from measurableSet_Icc),
      ae_restrict_of_ae almost_nonzero] with x hx hn
    have ht' := (temporal_gradient o h (off_lattice hx hn) t ht).tendsto
    simpa only [F,sub_self,norm_zero,Real.zero_rpow hp.ne'] using
      ((ht'.sub (tendsto_const_nhds (x := fderiv ℝ (v t) x))).norm.rpow_const (Or.inr hp.le))
  simpa only [F,integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := fun _ => 0) W (Eventually.of_forall hm)
    ((show ∀ᶠ s in 𝓝[Icc 0 P] t, s ∈ Icc 0 P from self_mem_nhdsWithin).mono hw) hi hlim

end GsqgSingular.Causal.Observed.EndMap

namespace GsqgSingular.Causal.Observed.Diagonal

open EndMap

variable {α b P p M t : ℝ} {A B : ℝ → ℝ} {f z : Field} {χ : Path} {v : Velocity} {x : Point}

theorem History.terminal_regular (h : History α b P f χ v z M A B) (hx : x ∉ range lattice) :
    ∃ r > 0, (∀ y ∈ ball x r, DifferentiableAt ℝ (v P) y) ∧
      ContinuousOn (fderiv ℝ (v P)) (ball x r) ∧
      TendstoUniformlyOn (fun t => fderiv ℝ (v t)) (fderiv ℝ (v P)) (𝓝[<] P) (ball x r) :=
  EndMap.terminal_regular h.1 h.2.2.2.2.2.2.2.1 hx

theorem History.gradient_continuity (h : History α b P f χ v z M A B) (hb : 0 < b)
    (hp : 0 < p) (ht : t ∈ Icc 0 P) :
    (∀ s ∈ Icc 0 P, IntegrableOn (fun x => ‖fderiv ℝ (v s) x - fderiv ℝ (v t) x‖ ^ p) cell) ∧
    Tendsto (fun s => ∫ x in cell, ‖fderiv ℝ (v s) x - fderiv ℝ (v t) x‖ ^ p)
      (𝓝[Icc 0 P] t) (𝓝 0) :=
  EndMap.gradient_continuity hb h.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.1 hp ht

end GsqgSingular.Causal.Observed.Diagonal
