/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedTraceFlow
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section

/-!
# Angular area and the exceptional fiber
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real
namespace GsqgSingular.Causal.Observed.EndMap

open GsqgSingular.Quotient TorusFlow StrictPeak FlowTorus

local instance : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩

variable {α P M s t : ℝ} {f z : Field} {χ : Path} {v : Velocity} {A B : ℝ → ℝ}
  (o : Outcome α P f χ v z M A B)

def angular : Torus → Torus := descend (Quotient.project ∘ exitMap o)

theorem projected : Periodic (Quotient.project ∘ exitMap o) := by
  intro x n
  simp only [Function.comp_apply,exit_lattice,map_add,project_lattice,add_zero]

theorem angular_continuous : Continuous (angular o) :=
  (continuous_descend_iff (projected o)).mpr
    (project_quotient.continuous.comp (exit_continuous o))

theorem angular_project (x : Point) :
    angular o (Quotient.project x) = Quotient.project (exitMap o x) :=
  descend_project (projected o) x

theorem angular_transport (x : Torus) :
    descend z (angular o x) = descend f x := by
  obtain ⟨x,rfl⟩ := project_quotient.surjective x
  rw [angular_project,descend_project o.periodic,descend_project o.blowup.1.regular.2,
    exit_transport o x]

theorem angular_zero : angular o 0 = 0 := by
  simpa only [map_zero,exit_zero] using angular_project o 0

theorem angular_fiber (x : Torus) : angular o x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_,fun h => h ▸ angular_zero o⟩
  have he := angular_transport o x
  rw [h] at he
  have h₀ := angular_transport o 0
  rw [angular_zero] at h₀
  by_contra hx
  exact ((strict_iff o.blowup.1.regular.2).mp o.peak x hx).ne (he.symm.trans h₀)

theorem angular_odd : Function.Odd (angular o) := by
  intro x
  obtain ⟨x,rfl⟩ := project_quotient.surjective x
  rw [← map_neg,angular_project,angular_project,exit_odd o x,map_neg]

theorem angular_preserving : MeasurePreserving (angular o) := by
  let g (t : ℝ) (x : Torus) := Quotient.project (run o t (rep x))
  have hflow (t : ℝ) (ht : t ∈ Ioo 0 P) : Continuous (g t) ∧ MeasurePreserving (g t) := by
    let k := of_solves (solved o ht)
    let a := TorusFlow.start k
    let b : Icc 0 t := ⟨t,right_mem_Icc.mpr ht.1.le⟩
    have he : g t = ⇑(torusFlow (solved o ht) a b) := by
      funext x
      simp only [g,run,dite_eq_left ht]
      rfl
    rw [he]
    exact ⟨(torusFlow (solved o ht) a b).continuous,torusFlow_preserving _ _ _⟩
  have hm := (angular_continuous o).measurable
  refine ⟨hm,ext_of_forall_integral_eq_of_IsFiniteMeasure ?_⟩
  intro F
  rw [integral_map hm.aemeasurable F.continuous.aestronglyMeasurable]
  have hl : Tendsto (fun t => ∫ x, F (g t x)) (𝓝[<] P) (𝓝 (∫ x, F (angular o x))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsLT o.blowup.2.1] with t ht
      exact (F.continuous.comp (hflow t ht).1).aestronglyMeasurable
    · exact Eventually.of_forall fun t => Eventually.of_forall fun x => F.norm_coe_le_norm (g t x)
    exact Eventually.of_forall fun x =>
      (F.continuous.comp project_quotient.continuous).continuousAt.tendsto.comp
        (run_tendsto o (rep x))
  refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT o.blowup.2.1] with t ht
  have hp := (hflow t ht).2
  have hi := integral_map (μ := volume) (f := ⇑F) hp.measurable.aemeasurable F.continuous.aestronglyMeasurable
  rw [hp.map_eq] at hi
  exact hi

theorem angular_surjective : Function.Surjective (angular o) := by
  intro y
  by_contra hy
  have hU := (isCompact_range (angular_continuous o)).isClosed.isOpen_compl
  have hp := hU.measure_ne_zero volume ⟨y,hy⟩
  apply hp
  rw [← (angular_preserving o).measure_preimage hU.measurableSet.nullMeasurableSet,
    preimage_compl,preimage_range,compl_univ,measure_empty]

end GsqgSingular.Causal.Observed.EndMap
