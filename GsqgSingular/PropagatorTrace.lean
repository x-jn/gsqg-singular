module

public import GsqgSingular.PropagatorPath
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Continuity for a moving scalar terminal constraint

The backward solution and the zero-data forward solution compute the
initial vector in ev:init. Only their endpoint values enter the formula.
We work in a Banach space of paths with a bounded linear map ι to the
energy space. The rotation R acts before ι and J acts after ι.
The later identification with the energy problem uses intertwining.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b s t z : ℝ} {A : ℝ → E →L[ℝ] E} {F : ℝ → E} {y : E}
    (hA : ContinuousOn A (Icc a b)) (hF : IntervalIntegrable F volume a b)
    (ι : E →L[ℝ] H) (R : E →L[ℝ] E) (J : H →L[ℝ] H)

/-- The coefficient multiplying the rotated initial normal uses the
energy norm of that normal. The source correction is evaluated by a
separate path started from zero at s. -/
def traceInitial (s t : ℝ) (y : E) (z : ℝ) : E :=
  ((z - ⟪J (ι y), ι (solveInt hA hF s 0 t)⟫) / ‖ι (flow hA t s y)‖^2) • R (flow hA t s y)

/-- Carry the selected initial value to the whole horizon, with constant
left extension. The terminal time t can precede the end of the horizon. -/
def tracePath (s t : ℝ) (y : E) (z : ℝ) : ℝ → E :=
  extendLeft s (solveInt hA hF s (traceInitial hA hF ι R J s t y z))

theorem tracePath_continuousOn (hs : s ∈ Icc a b) (t : ℝ) (y : E) (z : ℝ) :
    ContinuousOn (tracePath hA hF ι R J s t y z) (Icc a b) :=
  extendLeft_continuousOn ((solveInt_continuousOn hA hF hs _).mono (Icc_subset_Icc_left hs.1))

theorem tracePath_start (hs : s ∈ Icc a b) (t : ℝ) (y : E) (z : ℝ) :
    tracePath hA hF ι R J s t y z s = traceInitial hA hF ι R J s t y z := by
  rw [tracePath,extendLeft,max_self,solveInt_self hA hF hs]

omit [CompleteSpace E] in
/-- Strong solutions depend only on values within the interval. -/
theorem Solves.congr {X Y : ℝ → E} {x : E} (hX : Solves A F a b s x X)
    (hs : s ∈ Icc a b) (he : EqOn X Y (Icc a b)) : Solves A F a b s x Y := by
  refine ⟨hX.1.congr (by rw [uIcc_of_le (hs.1.trans hs.2)]; exact he),
    (he hs).symm.trans hX.2.1, ?_⟩
  filter_upwards [hX.2.2, Measure.ae_ne volume a, Measure.ae_ne volume b] with v hv ha hb h
  rw [← he h]
  exact (hv h).congr_of_eventuallyEq (he.symm.eventuallyEq_of_mem
    (Icc_mem_nhds (lt_of_le_of_ne h.1 ha.symm) (lt_of_le_of_ne h.2 hb)))

theorem tracePath_solves (hs : s ∈ Icc a b) (t : ℝ) (y : E) (z : ℝ) :
    Solves A F s b s (traceInitial hA hF ι R J s t y z) (tracePath hA hF ι R J s t y z) := by
  let x := traceInitial hA hF ι R J s t y z
  have hs' := left_mem_Icc.mpr hs.2
  exact Solves.congr (moving_solves hA hF hs hs' x) hs'
    ((moving_eqOn hA hF hs hs' x).mono (Icc_subset_Icc_left hs.1))

/-- The choice of scale of a local eigenvector does not affect the
initial data, if the prescribed scalar scales with it. -/
theorem traceInitial_smul {c : ℝ} (hc : c ≠ 0) (hne : ι (flow hA t s y) ≠ 0) (z : ℝ) :
    traceInitial hA hF ι R J s t (c • y) (c * z) = traceInitial hA hF ι R J s t y z := by
  have hn := norm_ne_zero_iff.mpr hne
  simp only [traceInitial,map_smul,real_inner_smul_left,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,smul_smul]
  congr 1
  field_simp

/-- In particular local representatives of the unstable line give
identical zero-bracket trajectories where the charts overlap. -/
theorem tracePath_smul {c : ℝ} (hc : c ≠ 0) (hne : ι (flow hA t s y) ≠ 0) (z : ℝ) :
    tracePath hA hF ι R J s t (c • y) (c * z) = tracePath hA hF ι R J s t y z := by
  rw [tracePath,tracePath,traceInitial_smul hA hF ι R J hc hne z]

section Continuity

variable {I : Type*} {l : Filter I} {A' : I → ℝ → E →L[ℝ] E}
    {F' : I → ℝ → E} {s' t' z' : I → ℝ} {y' : I → E}

/-- Stability of the transported terminal vector, including a moving
time of evaluation. -/
theorem flow_apply_tendsto
    (hA' : ∀ i, ContinuousOn (A' i) (Icc a b))
    (hs : s ∈ Icc a b) (hs' : ∀ i, s' i ∈ Icc a b)
    (ht : t ∈ Icc a b) (ht' : ∀ i, t' i ∈ Icc a b)
    (ha : Tendsto (fun i => ∫ v in a..b, ‖A v - A' i v‖) l (𝓝 0))
    (hu : Tendsto s' l (𝓝 s)) (hv : Tendsto t' l (𝓝 t)) (hy : Tendsto y' l (𝓝 y)) :
    Tendsto (fun i => flow (hA' i) (s' i) (t' i) (y' i)) l (𝓝 (flow hA s t y)) := by
  have hi : IntervalIntegrable (fun _ : ℝ => (0:E)) volume a b := intervalIntegrable_const
  have h := solves_tendstoUniformlyOn hA hA' hi (fun _ => hi) hs hs'
    (flow_solves hA hs y) (fun i => flow_solves (hA' i) (hs' i) (y' i)) ha
    (by simpa using (tendsto_const_nhds (x := (0:ℝ)) (f := l))) hu hy
  exact h.tendsto_comp (flow_deriv hA hs y t ht).continuousWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨hv,.of_forall ht'⟩)

/-- The only denominator is the squared energy norm at the limiting
initial time. In the energy model nonvanishing follows from invertibility. -/
theorem traceInitial_tendsto
    (hA' : ∀ i, ContinuousOn (A' i) (Icc a b))
    (hF' : ∀ i, IntervalIntegrable (F' i) volume a b)
    (hs : s ∈ Icc a b) (hs' : ∀ i, s' i ∈ Icc a b)
    (ht : t ∈ Icc a b) (ht' : ∀ i, t' i ∈ Icc a b)
    (hne : ι (flow hA t s y) ≠ 0)
    (ha : Tendsto (fun i => ∫ v in a..b, ‖A v - A' i v‖) l (𝓝 0))
    (hf : Tendsto (fun i => ∫ v in a..b, ‖F v - F' i v‖) l (𝓝 0))
    (hu : Tendsto s' l (𝓝 s)) (hv : Tendsto t' l (𝓝 t))
    (hy : Tendsto y' l (𝓝 y)) (hz : Tendsto z' l (𝓝 z)) :
    Tendsto (fun i => traceInitial (hA' i) (hF' i) ι R J (s' i) (t' i) (y' i) (z' i))
      l (𝓝 (traceInitial hA hF ι R J s t y z)) := by
  have hback := flow_apply_tendsto hA hA' ht ht' hs hs' ha hv hu hy
  have hpath := solveInt_tendstoUniformlyOn hA hA' hF hF' hs hs' ha hf hu
    (tendsto_const_nhds (x := (0:E)))
  have hforward := hpath.tendsto_comp (solveInt_continuousOn hA hF hs 0 t ht)
    (tendsto_nhdsWithin_iff.mpr ⟨hv,.of_forall ht'⟩)
  have hden := ((ι.continuous.tendsto _).comp hback).norm.pow 2
  have hpair := ((J.continuous.tendsto _).comp ((ι.continuous.tendsto _).comp hy)).inner
    (𝕜 := ℝ) ((ι.continuous.tendsto _).comp hforward)
  exact ((hz.sub hpair).div hden (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))).smul
    ((R.continuous.tendsto _).comp hback)

/-- The Banach-space path version of ev:cont, including nonzero prescribed
brackets for the principal wave and evaluation at an earlier terminal time. -/
theorem tracePath_tendstoUniformlyOn
    (hA' : ∀ i, ContinuousOn (A' i) (Icc a b))
    (hF' : ∀ i, IntervalIntegrable (F' i) volume a b)
    (hs : s ∈ Icc a b) (hs' : ∀ i, s' i ∈ Icc a b)
    (ht : t ∈ Icc a b) (ht' : ∀ i, t' i ∈ Icc a b)
    (hne : ι (flow hA t s y) ≠ 0)
    (ha : Tendsto (fun i => ∫ v in a..b, ‖A v - A' i v‖) l (𝓝 0))
    (hf : Tendsto (fun i => ∫ v in a..b, ‖F v - F' i v‖) l (𝓝 0))
    (hu : Tendsto s' l (𝓝 s)) (hv : Tendsto t' l (𝓝 t))
    (hy : Tendsto y' l (𝓝 y)) (hz : Tendsto z' l (𝓝 z)) :
    TendstoUniformlyOn (fun i => tracePath (hA' i) (hF' i) ι R J
      (s' i) (t' i) (y' i) (z' i)) (tracePath hA hF ι R J s t y z) l (Icc a b) := by
  have hx := traceInitial_tendsto hA hF ι R J hA' hF' hs hs' ht ht' hne ha hf hu hv hy hz
  have hp := solveInt_tendstoUniformlyOn hA hA' hF hF' hs hs' ha hf hu hx
  exact extendLeft_tendstoUniformlyOn (solveInt_continuousOn hA hF hs _) hs hs' hp hu

end Continuity
end GsqgSingular.Propagator
