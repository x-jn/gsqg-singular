/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseTransport
public import GsqgSingular.Horizontal.GraphLevel
public import GsqgSingular.GraphLevelTransfer

@[expose] public section

/-!
# Reconstruction from the lifted periodic equation

Everything in the graph equation is determined by the values on the
closed bands. An arbitrary off-band extension of the graph is allowed.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff Real

namespace GsqgSingular.GraphLevel.ErrorMode
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Horizontal.KernelData (Strip)

variable {m n N : ℕ} {ε L l : ℝ} {I : Set ℝ}
    {φ : ℝ → ℝ} {Z : Event → ℝ} {μ : Measure ℝ}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 950000

theorem graph_congr (hφ : Band.Bump ε φ) {f g : Field}
    (h : EqOn f g (univ ×ˢ domain ε)) (K : ℝ → ℝ → ℝ) (w x : ℝ)
    {y : ℝ} (hy : y ∈ domain ε) :
    graphPotential K w (signedDensity φ) f (x,y) =
      graphPotential K w (signedDensity φ) g (x,y) := by
  unfold graphPotential
  refine congrArg Neg.neg ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ domain ε
  · simp only [separation,h (show (x,y) ∈ univ ×ˢ domain ε from ⟨trivial,hy⟩),
      h (show (x-w*r,t) ∈ univ ×ˢ domain ε from ⟨trivial,ht⟩)]
  · simp only [GraphKernel.signed_support hφ ht,zero_mul]

theorem measurable_graph (hz : ContinuousOn Z (shape I (bands ε))) {s : ℝ} (hs : s ∈ I) :
    ∃ g : Field, Measurable g ∧ EqOn (GraphLevel.slice Z s) g (univ ×ˢ domain ε) := by
  classical
  rw [bands_eq_domain] at hz
  let U : Set Point := univ ×ˢ domain ε
  have hU : MeasurableSet U := MeasurableSet.univ.prod (measurableSet_Icc.union measurableSet_Icc)
  have hc : ContinuousOn (GraphLevel.slice Z s) U :=
    hz.comp ((continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd)
      (fun _ h => ⟨⟨hs,trivial⟩,h.2⟩)
  refine ⟨U.piecewise (GraphLevel.slice Z s) (fun _ => 0),
    hc.measurable_piecewise continuousOn_const hU,fun _ hx => ?_⟩
  exact (piecewise_eq_of_mem _ _ _ hx).symm

namespace Family.TorusResponse

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    {W : Weights T} {D : Family ε m} (R : D.TorusResponse W μ)

/-- The lifted equation evaluated in the original labels. -/
def Evolution (hn : n+1 ≤ m) (u : Strip W μ ε m) (Z : Event → ℝ)
    (I : Set ℝ) (s : ℝ) (t : T) : Prop :=
  ∀ (x : ℝ) (y : domain ε), HasDerivWithinAt (fun r => Z ((r,x),y))
    (coord (domain ε) n 0 (synth μ (coeff (R.transport hn u)) x t) y).re I s

theorem graph_equation [SigmaFinite μ] (hn : n+1 ≤ m) (hφ : Band.Bump ε φ)
    (hq : D.q = fun y => (signedDensity φ y : ℂ))
    (hc : D.c = GraphKernel.greenConstant D.α) (hχ : D.χ = fun _ => 1)
    {s : ℝ} (hs : s ∈ I) (hz : ContinuousOn Z (shape I (bands ε)))
    {t : T} (ht : W.w t ≤ 1) {u : Strip W μ ε m} (hu : ‖u‖ ≤ 1/32)
    (hrep : GraphKernel.Represents μ (atTime u t) (GraphLevel.slice Z s))
    {lam : ℝ → ℝ} (hl : lam s = W.ω t) :
    GraphEquation I ε (onPeriod D.L (periodicKernel D.α D.δ))
      (signedDensity φ) lam Z s 1 0 (fun _ => 0) ↔ R.Evolution hn u Z I s t := by
  obtain ⟨g,hg,he⟩ := measurable_graph hz hs
  have hr : GraphKernel.Represents μ (atTime u t) g := by
    intro x hx
    rw [hrep x hx,he (show x ∈ univ ×ˢ domain ε from ⟨trivial,hx⟩)]
  let K := onPeriod D.L (periodicKernel D.α D.δ)
  have hd (x : ℝ) (y : domain ε) :
      lam s * deriv (bracket K (signedDensity φ) (lam s) 1 0
        (GraphLevel.slice Z s) (fun _ => 0) y) x =
      (coord (domain ε) n 0 (synth μ (coeff (R.transport hn u)) x t) y).re := by
    have hB : bracket K (signedDensity φ) (lam s) 1 0 (GraphLevel.slice Z s)
        (fun _ => 0) y = fun a => graphPotential K (W.ω t) (signedDensity φ) g (a,y) := by
      funext a
      simp only [bracket,hl,one_mul,zero_div,zero_mul,sub_zero,add_zero]
      exact graph_congr hφ he K _ a y.property
    rw [hB,hl]
    exact R.graph_derivative hn hq hc hχ ht hu hg hr x y
  constructor
  · intro h x y
    rw [← hd x y]
    exact h x y ((bands_eq_domain ε).symm ▸ y.property)
  · intro h x y hy
    let z : domain ε := ⟨y,bands_eq_domain ε ▸ hy⟩
    exact (hd x z).symm ▸ h x z

end Family.TorusResponse

theorem synth_first_periodic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (hN : 0 < N) (f : ℝ → X) :
    Function.Periodic (synth (Mixed.first N hN) f) (2*π*N) := by
  intro x
  refine integral_congr_ae (Mixed.ae_atoms_iff.mpr ?_)
  intro j
  have hk : Mixed.firstGrid N hN j * (x + 2*π*N) =
      Mixed.firstGrid N hN j * x + j * (2*π) := by
    rw [mul_add,Mixed.firstGrid_apply]
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp
  dsimp only
  simp only [hk,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast,
    Complex.ofReal_ofNat,add_mul,Complex.exp_add]
  rw [mul_assoc (j:ℂ),Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem periodic_of_first (hN : 0 < N) (hgrid : l*L = 2*π*N)
    {f : Field} {u : ℝ → Jet (domain ε) m}
    (hrep : GraphKernel.Represents (Mixed.first N hN) u f)
    (y : ℝ) (hy : y ∈ bands ε) : Function.Periodic (fun x => f (x,y)) (l*L) := by
  intro x
  rw [bands_eq_domain] at hy
  apply Complex.ofReal_injective
  change (f (x + l*L,y) : ℂ) = (f (x,y) : ℂ)
  rw [← hrep _ hy,← hrep _ hy,hgrid]
  exact congrArg (fun z => value 0 z y) (synth_first_periodic hN u x)

variable [CompactSpace I] {W : Weights I}

/-- Both the displacement and the vertical slope have bound 1/32. -/
theorem graph_small (he : 0 < ε) (he' : ε ≤ 1/10) (hm : 0 < m)
    (hz : ContDiffOn ℝ 1 Z (shape I (bands ε)))
    (hw : ∀ t, W.w t ≤ 1) {u : Strip W μ ε m} (hu : ‖u‖ ≤ 1/32)
    (hrep : ∀ t : I, GraphKernel.Represents μ (atTime u t) (GraphLevel.slice Z t)) :
    ∀ q ∈ shape I (bands ε), |Z q| +
      ‖fderivWithin ℝ Z (shape I (bands ε)) q ((0,0),1)‖ ≤ 1/16 := by
  have hr (t : I) (x y : ℝ) (hy : y ∈ domain ε) :
      Z ((t,x),y) = (value 0 (synth μ (coeff u) x t) y).re := by
    rw [← synth_atTime]
    exact (congrArg Complex.re (hrep t (x,y) hy)).symm
  have hb (t : I) (x y : ℝ) (j : ℕ) :
      |(value j (synth μ (coeff u) x t) y).re| ≤ 1/32 := by
    refine (Complex.abs_re_le_norm _).trans (((finite_coeff u).value_le t x y j).trans ?_)
    rw [mass_coeff,ENNReal.toReal_ofReal (norm_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw t)).trans hu
  rintro ⟨⟨r,x⟩,y⟩ h
  let t : I := ⟨r,h.1.1⟩
  have hy : y ∈ domain ε := bands_eq_domain ε ▸ (show y ∈ bands ε from h.2)
  rw [hr t x y hy,vertical_derivative he he' hm hz hr t x y hy,Real.norm_eq_abs]
  exact (add_le_add (hb t x y 0) (hb t x y 1)).trans (by norm_num)

end GsqgSingular.GraphLevel.ErrorMode
