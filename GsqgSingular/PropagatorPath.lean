module

public import GsqgSingular.PropagatorMoving
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

/-! # The solution as a continuous function of Banach-space data

Use the ordinary supremum norm of continuous operator paths and the L¹
space of sources, so no choice of pointwise representatives enters the
continuity assumptions. These maps also carry strongly measurable data
to strongly measurable families of paths.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter
open scoped Topology

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Bochner source on a fixed time horizon. -/
abbrev Source (a b : ℝ) (E : Type*) [NormedAddCommGroup E] :=
  Lp E 1 (volume.restrict (Ioc a b))

/-- Operator path, source, time carrying the data, and value there. -/
abbrev Data (a b : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  C(Icc a b, E →L[ℝ] E) × Source a b E × Icc a b × E

namespace Data

def generator (p : Data a b E) (r : ℝ) : E →L[ℝ] E :=
  p.1 (projIcc a b (p.2.2.1.property.1.trans p.2.2.1.property.2) r)

theorem generator_continuousOn (p : Data a b E) :
    ContinuousOn (generator p) (Icc a b) :=
  (p.1.continuous.comp continuous_projIcc).continuousOn

theorem source_integrable (p : Data a b E) :
    IntervalIntegrable p.2.1 volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (p.2.2.1.property.1.trans p.2.2.1.property.2)).mpr (L1.integrable_coeFn p.2.1)

theorem generator_dist_le (p q : Data a b E) :
    (∫ r in a..b, ‖generator p r - generator q r‖) ≤ (b - a) * dist p.1 q.1 := by
  have hab := p.2.2.1.property.1.trans p.2.2.1.property.2
  have hi := ((generator_continuousOn p).sub (generator_continuousOn q)).norm
  have hf (r : ℝ) (_ : r ∈ Icc a b) :
      ‖generator p r - generator q r‖ ≤ dist p.1 q.1 := by
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist (projIcc a b hab r)
  have h := intervalIntegral.integral_mono_on hab (hi.intervalIntegrable_of_Icc (μ := volume) hab)
    (intervalIntegrable_const (c := dist p.1 q.1)) hf
  simpa only [intervalIntegral.integral_const,smul_eq_mul,Pi.sub_apply] using h

theorem source_dist (p q : Data a b E) :
    (∫ r in a..b, ‖p.2.1 r - q.2.1 r‖) = dist p.2.1 q.2.1 := by
  rw [intervalIntegral.integral_of_le (p.2.2.1.property.1.trans p.2.2.1.property.2),
    L1.dist_eq_integral_dist]
  simp only [dist_eq_norm]

variable {I : Type*} {l : Filter I} {q : I → Data a b E} {p : Data a b E}

/-- The supremum topology on generators controls their L¹ distance. -/
theorem generator_tendsto (h : Tendsto q l (𝓝 p)) :
    Tendsto (fun i => ∫ v in a..b, ‖generator p v - generator (q i) v‖) l (𝓝 0) := by
  have hab := p.2.2.1.property.1.trans p.2.2.1.property.2
  refine squeeze_zero (fun _ => intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _))
    (fun i => generator_dist_le p (q i)) ?_
  have hc : Continuous (fun r : Data a b E => (b - a) * dist p.1 r.1) := by fun_prop
  simpa only [Function.comp_def,dist_self,mul_zero] using (hc.tendsto p).comp h

theorem source_tendsto (h : Tendsto q l (𝓝 p)) :
    Tendsto (fun i => ∫ v in a..b, ‖p.2.1 v - (q i).2.1 v‖) l (𝓝 0) := by
  simp only [source_dist]
  simpa using (tendsto_const_nhds (x := p.2.1)).dist h.snd_nhds.fst_nhds

variable [CompleteSpace E]

/-- The solution in the supremum norm. -/
def path (p : Data a b E) : C(Icc a b, E) :=
  ⟨_,(solveInt_continuousOn (generator_continuousOn p) (source_integrable p)
    p.2.2.1.property p.2.2.2).domRestrict⟩

theorem path_apply (p : Data a b E) (t : Icc a b) :
    path p t = solveInt (generator_continuousOn p) (source_integrable p)
      p.2.2.1 p.2.2.2 t := rfl

theorem path_at_start (p : Data a b E) : path p p.2.2.1 = p.2.2.2 :=
  solveInt_self (generator_continuousOn p) (source_integrable p) p.2.2.1.property p.2.2.2

/-- Joint continuity for all data, with no restriction to the forward triangle. -/
theorem continuous_path : Continuous (path : Data a b E → C(Icc a b,E)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have ha := generator_tendsto (tendsto_id (x := 𝓝 p))
  have hf := source_tendsto (tendsto_id (x := 𝓝 p))
  have hu : Tendsto (fun q : Data a b E => (q.2.2.1:ℝ)) (𝓝 p) (𝓝 (p.2.2.1:ℝ)) :=
    (show Continuous (fun q : Data a b E => (q.2.2.1:ℝ)) by fun_prop).tendsto p
  have hx : Tendsto (fun q : Data a b E => q.2.2.2) (𝓝 p) (𝓝 p.2.2.2) :=
    (show Continuous (fun q : Data a b E => q.2.2.2) by fun_prop).tendsto p
  have h := solveInt_tendstoUniformlyOn (generator_continuousOn p) generator_continuousOn
    (source_integrable p) source_integrable p.2.2.1.property (fun q => q.2.2.1.property)
    ha hf hu hx
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp h)

/-- In particular, no separability assumption on the full space of
bounded operators is needed to pass from strongly measurable data. -/
theorem stronglyMeasurable_path {Ω : Type*} [MeasurableSpace Ω] {p : Ω → Data a b E}
    (hp : StronglyMeasurable p) : StronglyMeasurable (fun w => path (p w)) :=
  continuous_path.comp_stronglyMeasurable hp

/-- A constant left extension on the same fixed horizon. -/
def truncated (q : Icc a b × Data a b E) : C(Icc a b,E) :=
  ⟨fun t => path q.2 ⟨max (q.1:ℝ) (t:ℝ),
    q.1.property.1.trans (le_max_left _ _), max_le q.1.property.2 t.property.2⟩,
    by
      apply (path q.2).continuous.comp
      fun_prop⟩

theorem truncated_eq_moving (r : Icc a b) (p : Data a b E) (hs : r ≤ p.2.2.1)
    (t : Icc a b) :
    truncated (r,p) t = moving (generator_continuousOn p) (source_integrable p)
      r.property p.2.2.1 p.2.2.2 t :=
  (moving_eqOn (generator_continuousOn p) (source_integrable p)
    r.property ⟨hs,p.2.2.1.property.2⟩ p.2.2.2 t.property).symm

/-- Left extension and the solution operation are jointly continuous. -/
theorem continuous_truncated :
    Continuous (truncated : Icc a b × Data a b E → C(Icc a b,E)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let τ (w : (Icc a b × Data a b E) × Icc a b) : Icc a b :=
    ⟨max (w.1.1:ℝ) (w.2:ℝ), w.1.1.property.1.trans (le_max_left _ _),
      max_le w.1.1.property.2 w.2.property.2⟩
  have hτ : Continuous τ := by unfold τ; fun_prop
  exact (continuous_path.comp (continuous_snd.comp continuous_fst)).eval hτ

theorem stronglyMeasurable_truncated {Ω : Type*} [MeasurableSpace Ω]
    {q : Ω → Icc a b × Data a b E} (hq : StronglyMeasurable q) :
    StronglyMeasurable (fun w => truncated (q w)) :=
  continuous_truncated.comp_stronglyMeasurable hq

end Data

end GsqgSingular.Propagator
