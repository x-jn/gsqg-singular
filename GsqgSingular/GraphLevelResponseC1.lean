/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseTime
public import GsqgSingular.GraphLevelJoint
public import GsqgSingular.Horizontal.Reality

@[expose] public section

/-!
# The actual C¹ graph obtained from a Fourier trajectory

The three joint continuous derivatives are reconstructed on the closed
time interval and both closed label bands. The top vertical derivative
of the Fourier path need not be differentiable in time.
-/

noncomputable section
open Set MeasureTheory
open scoped Topology

namespace GsqgSingular.GraphLevel.ErrorMode.Time
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Horizontal.KernelData (Strip Hermitian)

variable {S ε : ℝ} {m n : ℕ} {μ : Measure ℝ} {W : Weights (J S)}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 950000

def column (h : 0 ≤ S) (u : Strip W μ ε m) (j : ℕ) (p : Event) : ℝ :=
  (value j (synth μ (coeff u) p.1.2 (projIcc 0 S h p.1.1)) p.2).re

theorem column_continuous (h : 0 ≤ S) (u : Strip W μ ε m) (j : ℕ) :
    ContinuousOn (column h u j) (shape (J S) (domain ε)) := by
  have hf : Continuous (fun p : Event =>
      synth μ (coeff u) p.1.2 (projIcc 0 S h p.1.1)) :=
    ((synth_continuous (finite_coeff u).integrable).comp continuous_fst.snd).eval
      (continuous_projIcc.comp continuous_fst.fst)
  intro p hp
  have hy : Filter.Tendsto Prod.snd (𝓝[shape (J S) (domain ε)] p) (𝓝[domain ε] p.2) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin mapsTo_snd_prod
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (value_tendsto j hf.continuousWithinAt.tendsto hy hp.2)

theorem column_eq (h : 0 ≤ S) (u : Strip W μ ε m) (t : J S)
    (x : ℝ) (y : domain ε) :
    column h u 0 ((t,x),y) = (coord (domain ε) m 0 (synth μ (coeff u) x t) y).re := by
  simp only [column,projIcc_of_mem h t.property,value,Compactness.rep_of_mem _ y.property,
    component_eq _ _ (Nat.zero_le m)]
  rfl

theorem column_represents [μ.IsNegInvariant] (h : 0 ≤ S)
    {u : Strip W μ ε m} (hu : Hermitian u) (t : J S) :
    GraphKernel.Represents μ (atTime u t) (GraphLevel.slice (column h u 0) t) := by
  intro z hz
  have he := hu.represents t z hz
  simpa only [KernelData.graph,synth_atTime,GraphLevel.slice,column,projIcc_of_mem h t.property]
    using he

theorem column_vertical (h : 0 ≤ S) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hm : 0 < m) (u : Strip W μ ε m) (t : J S) (x : ℝ) (y : ℝ) (hy : y ∈ domain ε) :
    HasDerivWithinAt (fun v => column h u 0 ((t,x),v))
      (column h u 1 ((t,x),y)) (domain ε) y := by
  have hv := deriv_component _ _ (domain_geometry he he').1
    (synth μ (coeff u) x t) hm hy
  simp only [column,projIcc_of_mem h t.property]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt _ hv

def scaledX {T : Type*} [TopologicalSpace T] [CompactSpace T] {V : Weights T}
    (hn : n+1 ≤ m) (u : Strip V μ ε m) : Strip V μ ε n :=
  (V.diff (domain ε) (by omega : 0+n+1 ≤ m)).map μ u

def horizontal (h : 0 ≤ S) (hn : n+1 ≤ m) (u : Strip W μ ε m) (p : Event) :=
  column h (scaledX hn u) 0 p / W.ω (projIcc 0 S h p.1.1)

theorem horizontal_continuous (h : 0 ≤ S) (hn : n+1 ≤ m) (u : Strip W μ ε m) :
    ContinuousOn (horizontal h hn u) (shape (J S) (domain ε)) :=
  (column_continuous h (scaledX hn u) 0).div
    (W.ω.continuous.comp (continuous_projIcc.comp continuous_fst.fst)).continuousOn
    (fun _ _ => (W.ω_pos _).ne')

theorem column_horizontal (h : 0 ≤ S) (hn : n+1 ≤ m) (u : Strip W μ ε m)
    (t : J S) (x : ℝ) (y : domain ε) :
    HasDerivAt (fun a => column h u 0 ((t,a),y)) (horizontal h hn u ((t,x),y)) x := by
  have hω := (W.ω_pos t).ne'
  have hd := synth_diff (by omega : 0+n+1 ≤ m) u t 0 (x/W.ω t)
  simp only [zero_add,mul_div_cancel₀ _ hω,component_eq _ _ (Nat.zero_le m)] at hd
  have he := (ContinuousMap.evalCLM ℝ y).hasFDerivAt.comp_hasDerivAt _ hd
  have hr : HasDerivAt (fun r => column h u 0 ((t,W.ω t*r),y))
      (column h (scaledX hn u) 0 ((t,x),y)) (x/W.ω t) := by
    simp_rw [column_eq]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ he
  have hx := hr.comp x ((hasDerivAt_id' x).div_const (W.ω t))
  simpa only [Function.comp_def,mul_div_cancel₀ _ hω,mul_one_div,horizontal,
    projIcc_of_mem h t.property] using hx

theorem column_read (h : 0 ≤ S) (u : Strip W μ ε m) (x : ℝ)
    (y : domain ε) (r : ℝ) :
    column h u 0 ((r,x),y) = (read h y (synth μ (coeff u) x) r).re := by
  simp only [column,read,coordCLM_apply,value,Compactness.rep_of_mem _ y.property,
    component_eq _ _ (Nat.zero_le m)]
  rfl

theorem column_time {h : 0 ≤ S} {u : Strip W μ ε m} {v : Strip W μ ε n}
    (heq : ∀ᵐ k ∂μ, Derivative h (coeff u k) (coeff v k))
    (t : J S) (x : ℝ) (y : domain ε) :
    HasDerivWithinAt (fun s => column h u 0 ((s,x),y)) (column h v 0 ((t,x),y)) (J S) t := by
  have ht := synth_derivative h (finite_coeff u).integrable (finite_coeff v).integrable
    heq x t y
  simp_rw [column_read]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt _ ht

/-- The order of the right hand side may be lower than the order of
the graph, even zero. -/
theorem joint (hS : 0 < S) (he : 0 < ε) (he' : ε ≤ 1/10) (hm : 0 < m)
    {u : Strip W μ ε m} {v : Strip W μ ε n}
    (heq : ∀ᵐ k ∂μ, Derivative hS.le (coeff u k) (coeff v k)) :
    ContDiffOn ℝ 1 (column hS.le u 0) (shape (J S) (bands ε)) := by
  rw [bands_eq_domain]
  refine contDiffOn_event (uniqueDiffOn_Icc hS) (convex_Icc _ _) (domain_geometry he he').2
    (column_continuous hS.le v 0) (horizontal_continuous hS.le (n := 0) hm u)
    (column_continuous hS.le u 1) ?_ ?_ ?_
  · exact fun t ht x y hy => column_time heq ⟨t,ht⟩ x ⟨y,hy⟩
  · exact fun t ht x y hy => column_horizontal hS.le (n := 0) hm u ⟨t,ht⟩ x ⟨y,hy⟩
  · exact fun t ht => column_vertical hS.le he he' hm u ⟨t,ht⟩

end GsqgSingular.GraphLevel.ErrorMode.Time

namespace GsqgSingular.GraphLevel.ErrorMode.Family.TorusResponse
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Horizontal.KernelData (Strip Hermitian)
open Time (column J)

variable {S ε : ℝ} {m n : ℕ} {μ : Measure ℝ} [μ.IsNegInvariant]
    {W : Weights (J S)} {D : Family ε m} {φ : ℝ → ℝ} (R : D.TorusResponse W μ)

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 950000

/-- The Fourier trajectory supplies the graph, its C¹ regularity, the
two pointwise size bounds, and the pointwise time equation. -/
theorem admissible_graph [SigmaFinite μ] (hS : 0 < S) (hφ : Band.Bump ε φ)
    (hq : D.q = fun y => (signedDensity φ y : ℂ))
    (hc : D.c = GraphKernel.greenConstant D.α) (hχ : D.χ = fun _ => 1)
    (hw : ∀ t, W.w t ≤ 1) {lam : ℝ → ℝ} (hω : ∀ t : J S, lam t = W.ω t)
    {hn : n+1 ≤ m} {u : Strip W μ ε m} (hu : ‖u‖ ≤ 1/32) (hr : Hermitian u)
    (heq : R.FrequencyEquation hS.le hn u) :
    let Z := column hS.le u 0
    Admissible ε (J S) (signedDensity φ) Z ∧
      (∀ t : J S, GraphKernel.Represents μ (atTime u t) (GraphLevel.slice Z t)) ∧
      (∀ t ∈ J S, GraphEquation (J S) ε (onPeriod D.L (periodicKernel D.α D.δ))
        (signedDensity φ) lam Z t 1 0 (fun _ => 0)) := by
  intro Z
  have hz := Time.joint (v := R.transport hn u) hS D.small D.upper D.order heq
  have hrep := Time.column_represents hS.le hr
  have hsmall := graph_small D.small D.upper D.order hz hw hu hrep
  refine ⟨admissible_of_bump hφ D.small D.upper hz hsmall,hrep,?_⟩
  intro t ht
  let s : J S := ⟨t,ht⟩
  exact (R.graph_equation hn hφ hq hc hχ ht hz.continuousOn (hw s) hu (hrep s) (hω s)).mpr
    (R.evolution_of_frequency hrep heq s)

end GsqgSingular.GraphLevel.ErrorMode.Family.TorusResponse
