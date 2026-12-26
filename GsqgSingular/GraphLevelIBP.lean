/- Jianuo Xu, 2026. CC BY 4.0. Adapted from the compactly supported
   formula in GsqgSingular.PVCommutator for arbitrary strip kernels. -/
module

public import GsqgSingular.GraphLevelPrincipal

@[expose] public section

/-!
# The physical velocity as a principal value

This argument applies both to the complete Green kernel and to a
smooth even cutoff, including the derivative of the cutoff.
-/

noncomputable section

namespace GsqgSingular.GraphLevel

open Set Filter MeasureTheory PV PV.Convolution GlobalEnergy
open scoped ContDiff Topology

variable {α B C e t M : ℝ} {f χ : Field} {K : ℝ → ℝ → ℝ}
  {p lam : ℝ → ℝ} {I : Set ℝ} {Z : Event → ℝ}

namespace Principal

/-- Agreement of the compensated velocity integral and the integral with a
derivative placed on the scalar. Only the displayed component is required. -/
theorem action_eq (ha : 1 < α) (hc : ContDiff ℝ 1 χ) (hb : ∀ z, |χ z| ≤ 1)
    (hf : ContDiff ℝ 1 f) (hv : ∀ z, f z ∈ Icc (0:ℝ) 1) (x : Point) (i : Bool)
    (hi : Integrable (fun z => (χ * green α) z * fderiv ℝ f (x-z) (axis (!i))))
    (hk : Integrable (fun z => PV.Convolution.scaled α 1 χ i z * (f (x-z)-f x))) :
    action (PV.Convolution.scaled α 1 χ i) f x =
      (if i then 1 else -1) * ∫ z, (χ * green α) z * fderiv ℝ f (x-z) (axis (!i)) := by
  let s : ℝ := if i then 1 else -1
  let U : Field := fun z => s * (χ * green α) z
  let V : Field := fun z => f (x-z) - f x
  let v := axis (!i)
  have hU (z : Point) (hz : z ≠ 0) : DifferentiableAt ℝ U z ∧
      fderiv ℝ U z v = PV.Convolution.scaled α 1 χ i z := by
    have hh : DifferentiableAt ℝ (χ * green α) z :=
      (hc.differentiable one_ne_zero z).mul (green_differentiable α hz)
    refine ⟨hh.const_mul _,?_⟩
    unfold U
    rw [← scaled_gradient ha hc 1 i hz,fderiv_const_mul hh]
    cases i <;> simp [s,v,axis,component,Synthesis.rotatedGradient]
  have hV (z : Point) : DifferentiableAt ℝ V z ∧ fderiv ℝ V z v = -fderiv ℝ f (x-z) v := by
    have h := (((hf.differentiable one_ne_zero (x-z)).hasFDerivAt).comp z
      ((hasFDerivAt_const (𝕜 := ℝ) x z).sub (hasFDerivAt_id z))).sub_const (f x)
    refine ⟨h.differentiableAt,?_⟩
    change fderiv ℝ (fun y => (f ∘ HSub.hSub x) y - f x) z v = _
    rw [h.fderiv]
    simp
  have hV' (z : Point) : fderiv ℝ V z v = -fderiv ℝ f (x-z) v := (hV z).2
  have hV₁ (z : Point) : |V z| ≤ 1 := by
    unfold V
    exact abs_le.mpr ⟨by linarith [(hv x).2,(hv (x-z)).1],
      by linarith [(hv x).1,(hv (x-z)).2]⟩
  have h₁ : Integrable (fun z => U z * fderiv ℝ V z v) := by
    simp only [hV',U,mul_neg,mul_assoc]
    exact (hi.const_mul s).neg
  have he : (fun z => PV.Convolution.scaled α 1 χ i z * (f (x-z)-f x)) =ᵐ[volume]
      fun z => fderiv ℝ U z v * V z := by
    filter_upwards with z
    by_cases hz : z = 0
    · simp [hz,V]
    exact congrArg (· * V z) (hU z hz).2.symm
  have h₃ (r : ℝ) (hr : r ≠ 0) :
      Integrable (fun u => U (line (!i) r u) * V (line (!i) r u)) := by
    simp only [U,mul_assoc]
    exact (line_product ha hc.continuous hb
      (continuous_iff_continuousAt.mpr (fun z => (hV z).1.continuousAt))
      hV₁ (!i) hr).const_mul s
  have ht := plane_ibp (U := U) (V := V) (fun z hz => (hU z hz).1)
    (fun z => (hV z).1) (!i) h₁ (hk.congr he) h₃
  rw [action,integral_congr_ae he,← neg_inj,← ht]
  change (∫ z, U z * fderiv ℝ V z v) = _
  simp_rw [hV',U,mul_neg,mul_assoc,integral_neg,integral_const_mul]
  rfl

end Principal

/-- Componentwise principal values for the actual gradient of the kernel.
The integrals with a positive disk removed are absolutely convergent. -/
def IsPrincipalValue (K : ℝ → ℝ → ℝ) (f : Field) (x : Point) : Prop :=
  ∀ i : Bool,
    let g (z : Point) := component i (Synthesis.rotatedGradient (Function.uncurry K) z) * f (x-z)
    (∀ ε : ℝ, 0 < ε → IntegrableOn g (exterior ε)) ∧
      Tendsto (fun ε => ∫ z in exterior ε, g z) (𝓝[>] (0 : ℝ))
        (𝓝 (component i (velocity K f x)))

theorem Admissible.principal_value (A : Admissible e I p Z)
    (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (hn : Normalized e p) (hK : StripKernel K) (ht : t ∈ I)
    (hm : 0 ≤ M) (hM : HorizontalBound I e Z t M)
    (ha : 1 < α) (hb : α < 2) (heq : Function.uncurry K = χ * green α)
    (hc : ContDiff ℝ 1 χ) (he : ∀ z, χ (-z) = χ z) (hχ : ∀ z, |χ z| ≤ 1)
    (hD : ∀ z, radius z * ‖fderiv ℝ χ z‖ ≤ B) (x : Point) :
    IsPrincipalValue K (slice (W p lam Z) t) x := by
  intro i g
  let f := slice (W p lam Z) t
  let H := PV.Convolution.scaled α 1 χ i
  let v := axis (!i)
  have hf : ContDiff ℝ 1 f := slice_smooth (A.W_C1 hi hl) ht
  have hv (z : Point) : f z ∈ Icc (0:ℝ) 1 := (A.W_bounds ht z.1 z.2 hn.upper hn.mass).1
  obtain ⟨P,hP,hp⟩ := A.bounded_density
  have hH := scaled_bound ha hb zero_lt_one hc he hχ hD i
  have hk := Principal.compensation hH hf hv (A.gradient_bound hi hl ht hP hp hm hM) x
  obtain ⟨hI,hd⟩ := (A.potential_C1 hi hl hn hK ht hm hM).2 x
  have hder : Integrable (fun z => (χ * green α) z * fderiv ℝ f (x-z) v) := by
    rw [← heq]
    exact (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hI
  have hu : component i (velocity K f x) = action H f x := by
    unfold H
    rw [Principal.action_eq ha hc hχ hf hv x i hder hk]
    unfold velocity
    have hs (D : Point →L[ℝ] ℝ) :
        component i (hamiltonian D) = (if i then 1 else -1) * D (axis (!i)) := by
      cases i <;> simp [axis,component,hamiltonian]
    rw [hs,hd.fderiv,ContinuousLinearMap.integral_apply hI,← heq]
    rfl
  have hg (ε : ℝ) (hε : 0 < ε) :
      g =ᵐ[volume.restrict (exterior ε)] fun z => H z * f (x-z) := by
    filter_upwards [ae_restrict_mem (exterior_measurable ε)] with z hz
    have h0 : z ≠ 0 := by
      intro h
      have hh : ε < radius z := hz
      simp [h,radius,sqLen] at hh
      linarith
    unfold g H
    rw [heq,← scaled_gradient ha hc 1 i h0,Real.one_rpow,one_mul]
  constructor
  · intro ε hε
    have hJ := kernel_integrableOn zero_lt_one hH hε
    refine Integrable.congr ?_ (hg ε hε).symm
    refine Integrable.mono hJ (hH.measurable.aestronglyMeasurable.mul
      (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    change ‖H z * f (x-z)‖ ≤ ‖H z‖
    rw [norm_mul,Real.norm_eq_abs (f _),abs_of_nonneg (hv _).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (hv _).2
  · rw [hu]
    refine (principal_of_integrable zero_lt_one hH x hk).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact integral_congr_ae (hg ε hε).symm

end GsqgSingular.GraphLevel
