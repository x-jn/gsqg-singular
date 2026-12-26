/- Jianuo Xu, 2026. CC BY 4.0. Differentiation under the integral adapted
   from x-jn/gsqg-blowup, Gsqg/LevelGraph.lean, commit
   5315524442723829cee65b04dccfa85617ac1f0a, now with horizontal tails. -/
module

public import GsqgSingular.GraphLevelGradient
public import GsqgSingular.GraphLevelRestriction
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# Move the potential derivative onto the scalar

The dominating function has bounded vertical support and an infinite
horizontal tail. The kernel itself is integrated against DW, including
at observation points outside the active sheets.
-/

noncomputable section

namespace GsqgSingular.GraphLevel

open Set Filter MeasureTheory
open scoped ContDiff Topology

variable {e t M : ℝ} {p lam : ℝ → ℝ} {I : Set ℝ} {Z : Event → ℝ}
  {K : ℝ → ℝ → ℝ}

/-- The integrand in the derivative, as an actual bounded linear functional. -/
def derivativeIntegrand (K : ℝ → ℝ → ℝ) (f : Field) (z q : Point) : Point →L[ℝ] ℝ :=
  K q.1 q.2 • fderiv ℝ f (z-q)

/-- Rotate the differential by J. -/
def hamiltonian (d : Point →L[ℝ] ℝ) : Point := (-d (0,1), d (1,0))

/-- The physical velocity uses the spatial derivative of the actual convolution. -/
def velocity (K : ℝ → ℝ → ℝ) (w : Field) (z : Point) : Point :=
  hamiltonian (fderiv ℝ (potential K w) z)

namespace Admissible

variable (A : Admissible e I p Z)
include A

/-- Differentiability, absolute integrability and continuity of the
spatial derivative of the potential. -/
theorem potential_C1 (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (hn : Normalized e p) (hK : StripKernel K) (ht : t ∈ I)
    (hm : 0 ≤ M) (hM : HorizontalBound I e Z t M) :
    let f := slice (W p lam Z) t
    ContDiff ℝ 1 (potential K f) ∧ ∀ z : Point,
      Integrable (derivativeIntegrand K f z) ∧
      HasFDerivAt (potential K f) (∫ q : Point, derivativeIntegrand K f z q) z := by
  intro f
  have hf : ContDiff ℝ 1 f := slice_smooth (A.W_C1 hi hl) ht
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨P,hp,hP⟩ := A.bounded_density
  let B (z : Point) := |z.2| + 3
  let C := (1 + |lam t| * M) * (2 * P)
  let b (z q : Point) := ‖window K (B z) q‖ * C
  have hb (z : Point) : Integrable (b z) :=
    (hK.integrable_window (B z)).norm.mul_const C
  let U (z : Point) := {x : Point | |x.2| < |z.2| + 1}
  have hu (z : Point) : U z ∈ 𝓝 z := by
    apply (isOpen_lt continuous_snd.abs continuous_const).mem_nhds
    exact lt_add_one _
  have he (z x : Point) (hx : x ∈ U z) (q : Point) :
      ‖derivativeIntegrand K f x q‖ ≤ b z q := by
    change |x.2| < |z.2| + 1 at hx
    unfold derivativeIntegrand b
    by_cases hq : q.2 ∈ Icc (-(B z)) (B z)
    · rw [window,indicator_of_mem hq]
      exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left
        (A.gradient_bound hi hl ht hp hP hm hM (x-q)) (norm_nonneg _))
    · have hq' : B z < |q.2| := lt_of_not_ge (mt abs_le.mp hq)
      have hz : ¬(3/4 < |(x-q).2| ∧ |(x-q).2| < 5/4) := by
        change ¬(3/4 < |x.2-q.2| ∧ |x.2-q.2| < 5/4)
        unfold B at hq'
        intro hh
        linarith [hh.2,abs_sub_abs_le_abs_sub q.2 x.2,abs_sub_comm q.2 x.2]
      have h0 : fderiv ℝ f (x-q) = 0 := A.gradient_vanishes hi hl ht hz
      simp [h0,window,indicator_of_notMem hq]
  have hme (x : Point) : AEStronglyMeasurable (derivativeIntegrand K f x) volume :=
    hK.measurable.aestronglyMeasurable.smul
      (hdf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hd (z : Point) :
      HasFDerivAt (potential K f) (∫ q : Point, derivativeIntegrand K f z q) z := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x q => K q.1 q.2 * f (x-q)) (F' := derivativeIntegrand K f)
      (hu z) ?_ (A.potential_integrable hi hl hn hK ht z) (hme z)
      (Eventually.of_forall fun q x hx => he z x hx q) (hb z) ?_
    · exact Eventually.of_forall fun x => hK.measurable.aestronglyMeasurable.mul
        (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · filter_upwards with q x _
      have dx : HasFDerivAt (fun w => f (w-q)) (fderiv ℝ f (x-q)) x := by
        simpa using! (hf.differentiable one_ne_zero (x-q)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).sub (hasFDerivAt_const q x))
      exact dx.const_smul (K q.1 q.2)
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨_,?_,hd⟩,fun z =>
    ⟨(hb z).mono' (hme z) (Eventually.of_forall
      (he z z (mem_of_mem_nhds (hu z)))),hd z⟩⟩
  apply continuous_iff_continuousAt.mpr
  intro z
  refine continuousAt_of_dominated (F := derivativeIntegrand K f)
    (Eventually.of_forall hme) ?_ (hb z) ?_
  · filter_upwards [hu z] with x hx
    exact Eventually.of_forall (he z x hx)
  · filter_upwards with q
    have hq : Continuous (fun x : Point => K q.1 q.2 • fderiv ℝ f (x-q)) :=
      (continuous_const (y := K q.1 q.2)).smul
        (hdf.comp (continuous_id.sub (continuous_const (y := q))))
    exact hq.continuousAt

/-- The Hamiltonian velocity is the convolution of the kernel with J∇W,
using the same unnormalized Lebesgue measure. -/
theorem velocity_eq (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (hn : Normalized e p) (hK : StripKernel K) (ht : t ∈ I)
    (hm : 0 ≤ M) (hM : HorizontalBound I e Z t M) (z : Point) :
    let f := slice (W p lam Z) t
    velocity K f z = ∫ q : Point, K q.1 q.2 • hamiltonian (fderiv ℝ f (z-q)) := by
  intro f
  obtain ⟨hI,hD⟩ := (A.potential_C1 hi hl hn hK ht hm hM).2 z
  let J : (Point →L[ℝ] ℝ) →L[ℝ] Point :=
    (-(ContinuousLinearMap.apply ℝ ℝ ((0,1) : Point))).prod
      (ContinuousLinearMap.apply ℝ ℝ ((1,0) : Point))
  change J (fderiv ℝ (potential K f) z) = _
  rw [hD.fderiv, ← J.integral_comp_comm hI]
  exact integral_congr_ae (Eventually.of_forall fun q =>
    J.map_smul (K q.1 q.2) (fderiv ℝ f (z-q)))

end Admissible
end GsqgSingular.GraphLevel
