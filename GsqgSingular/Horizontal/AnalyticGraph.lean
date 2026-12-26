/- Adapted from Jianuo Xu, https://github.com/x-jn/gsqg-blowup, Gsqg/AnalyticGraph.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   https://creativecommons.org/licenses/by/4.0/
   Imports and namespace changed for the present strip construction. -/
module

public import GsqgSingular.Horizontal.VerticalProduct
public import GsqgSingular.Horizontal.VerticalSmooth
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Exponentially weighted horizontal profiles (§3.1 and Proposition 3.9)

The extended norm records the analytic radius, the horizontal weight
exponent and the scale. This is a uniform horizontal weight on a Banach space.
The total-order norm uses different powers on each vertical coordinate
and is defined separately in Horizontal.Total. Finiteness is retained
explicitly, including at radius zero.
-/

open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace GsqgSingular.Horizontal.AnalyticGraph
open Wiener VerticalJet StarProduct

variable {μ : Measure ℝ} {a : ℕ} {ρ L : ℝ}
  {X : Type*} [NormedAddCommGroup X] {f : ℝ → X}

/-- The mixed Wiener norm |f|_{(a,m),ρ} for X = Cᵐ(E). -/
def mass (μ : Measure ℝ) (a : ℕ) (ρ L : ℝ) (f : ℝ → X) : ℝ≥0∞ :=
  ∫⁻ k, ‖f k‖ₑ * joint a ρ L k ∂μ

/-- Measurable coefficients with finite weighted mass. -/
structure IsGraph (μ : Measure ℝ) (a : ℕ) (ρ L : ℝ) (f : ℝ → X) : Prop where
  measurable : AEStronglyMeasurable f μ
  finite : mass μ a ρ L f < ∞

theorem mass_bracket (hf : AEStronglyMeasurable f μ) :
    mass μ a ρ L f =
      bracket μ ρ (fun k => ‖f k‖ₑ * (1 + horizontal L k)^a) := by
  have h : AEMeasurable (fun k => ‖f k‖ₑ * (1 + horizontal L k)^a) μ :=
    hf.eNorm.mul ((measurable_const.add (measurable_horizontal L)).pow_const a).aemeasurable
  rw [mass, bracket, Wiener.mass, lintegral_withDensity_eq_lintegral_mul₀ h
    (measurable_analytic ρ).aemeasurable]
  apply lintegral_congr
  intro k
  simp only [joint, Pi.mul_apply]
  ac_rfl

theorem mass_zero (μ : Measure ℝ) (L : ℝ) (f : ℝ → X) :
    mass μ 0 0 L f = ∫⁻ k, ‖f k‖ₑ ∂μ := by
  simp [mass, joint, analytic]

theorem one_le_joint (a : ℕ) (hρ : 0 ≤ ρ) (L k : ℝ) : 1 ≤ joint a ρ L k := by
  unfold joint
  have ha : 1 ≤ analytic ρ k :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by positivity))
  exact one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ (le_add_right le_rfl))

theorem mass_mono {b : ℕ} {σ : ℝ} (h : a ≤ b) (hr : ρ ≤ σ) (μ : Measure ℝ) (L : ℝ)
    (f : ℝ → X) : mass μ a ρ L f ≤ mass μ b σ L f := by
  apply lintegral_mono
  intro k
  apply mul_le_mul_right
  have he : analytic ρ k ≤ analytic σ k := ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (abs_nonneg k)))
  exact mul_le_mul' he (pow_le_pow_right₀ (le_add_right le_rfl) h)

theorem IsGraph.mono {b : ℕ} {σ : ℝ} (hf : IsGraph μ a ρ L f)
    (h : b ≤ a) (hr : σ ≤ ρ) : IsGraph μ b σ L f :=
  ⟨hf.measurable, lt_of_le_of_lt (mass_mono h hr μ L f) hf.finite⟩

theorem IsGraph.integrable (hf : IsGraph μ a ρ L f) (hρ : 0 ≤ ρ) : Integrable f μ := by
  refine ⟨hf.measurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  rw [← mass_zero μ L f]
  exact (hf.mono (Nat.zero_le a) hρ).finite

theorem IsGraph.integral_norm_le (hf : IsGraph μ a ρ L f) (hρ : 0 ≤ ρ) :
    (∫ k, ‖f k‖ ∂μ) ≤ (mass μ a ρ L f).toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal hf.finite.ne,
    ofReal_integral_norm_eq_lintegral_eNorm (hf.integrable hρ), ← mass_zero μ L f]
  exact mass_mono (Nat.zero_le a) hρ μ L f

theorem mass_map_le {Y : Type*} [NormedAddCommGroup Y] {g : ℝ → Y} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ᵐ k ∂μ, ‖g k‖ ≤ C * ‖f k‖) :
    mass μ a ρ L g ≤ ENNReal.ofReal C * mass μ a ρ L f := by
  rw [mass, mass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [h] with k hk
  have he := ENNReal.ofReal_le_ofReal hk
  rw [ENNReal.ofReal_mul hC, ofReal_norm, ofReal_norm] at he
  rw [← mul_assoc]
  exact mul_le_mul_left he _

/-- A.e.-measurable majorants suffice. No convention at zero is
discarded as a Lebesgue null set. -/
theorem star_mass_le [SigmaFinite μ] (hm : (μ ∗ μ) ≪ μ) (a : ℕ)
    (hρ : 0 ≤ ρ) (hL : 0 ≤ L) {u v : ℝ → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    (∫⁻ k, Wiener.star μ u v k * joint a ρ L k ∂μ) ≤
      (∫⁻ k, u k * joint a ρ L k ∂μ) * ∫⁻ k, v k * joint a ρ L k ∂μ := by
  have hw := measurable_joint a ρ L
  have he {q : ℝ → ℝ≥0∞} (hq : AEMeasurable q μ) :
      (∫⁻ k, q k * joint a ρ L k ∂μ) = ∫⁻ k, joint a ρ L k ∂μ.withDensity q :=
    (lintegral_withDensity_eq_lintegral_mul₀ hq hw.aemeasurable).symm
  rw [he (measurable_star _ _ _).aemeasurable, he hu, he hv, star_spec hm,
    Measure.lintegral_conv hw, ← lintegral_mul_const _ hw]
  refine lintegral_mono fun x => ?_
  rw [← lintegral_const_mul _ hw]
  exact lintegral_mono (joint_add a hρ hL x)

variable [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
theorem IsGraph.synth_bound (hf : IsGraph μ a ρ L f) (hρ : 0 ≤ ρ) (x : ℝ) :
    ‖synth μ f x‖ ≤ (mass μ a ρ L f).toReal := by
  refine le_trans ?_ (hf.integral_norm_le hρ)
  apply norm_integral_le_of_norm_le (hf.integrable hρ).norm
  refine ae_of_all _ fun k => ?_
  simp only [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]

/-- Any bounded bilinear operation on the profile spaces preserves
the horizontal weights, including the radius and a horizontal derivative. -/
theorem product [SigmaFinite μ] (hm : (μ ∗ μ) ≪ μ)
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (B : X →L[ℂ] Y →L[ℂ] Z) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ u v, ‖B u v‖ ≤ C * ‖u‖ * ‖v‖)
    {g : ℝ → Y} (hf : IsGraph μ a ρ L f) (hg : IsGraph μ a ρ L g)
    (hρ : 0 ≤ ρ) (hL : 0 ≤ L) :
    ∃ H : ℝ → Z, IsGraph μ a ρ L H ∧
      (∀ x, synth μ H x = B (synth μ f x) (synth μ g x)) ∧
      mass μ a ρ L H ≤ ENNReal.ofReal C * mass μ a ρ L f * mass μ a ρ L g := by
  obtain ⟨H, hH, he, hp⟩ := StarProduct.product hm B (hf.integrable hρ) (hg.integrable hρ)
  let u := fun k => ENNReal.ofReal C * ‖f k‖ₑ
  let v := fun k => ‖g k‖ₑ
  have hu : AEMeasurable u μ := aemeasurable_const.mul hf.measurable.eNorm
  have hv : AEMeasurable v μ := hg.measurable.eNorm
  have hd : (fun k => ‖H k‖ₑ) ≤ᵐ[μ] Wiener.star μ u v := by
    simp only [← ofReal_norm]
    refine hp (normSeminorm ℝ Z) continuous_norm u v hu hv ?_
    refine ae_of_all _ fun z => ?_
    have hk := ENNReal.ofReal_le_ofReal (hB (f z.1) (g z.2))
    rw [ENNReal.ofReal_mul (mul_nonneg hC (norm_nonneg _)),
      ENNReal.ofReal_mul hC, ofReal_norm (f z.1), ofReal_norm (g z.2)] at hk
    exact hk
  have hb : mass μ a ρ L H ≤ ENNReal.ofReal C * mass μ a ρ L f * mass μ a ρ L g := by
    have hi : (∫⁻ k, u k * joint a ρ L k ∂μ) = ENNReal.ofReal C * mass μ a ρ L f := by
      simp only [u, mul_assoc, mass, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hstar := star_mass_le hm a hρ hL hu hv
    rw [hi] at hstar
    refine le_trans ?_ hstar
    apply lintegral_mono_ae
    filter_upwards [hd] with k hk using mul_le_mul_left hk _
  exact ⟨H, ⟨hH.1, hb.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    hf.finite) hg.finite)⟩, he, hb⟩


omit [CompleteSpace X] in
theorem IsGraph.contract {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (hf : IsGraph μ a ρ L f) (T : X →L[ℂ] Y) (hT : ‖T‖ ≤ 1) :
    IsGraph μ a ρ L (fun k => T (f k)) ∧
    mass μ a ρ L (fun k => T (f k)) ≤ mass μ a ρ L f := by
  have h : mass μ a ρ L (fun k => T (f k)) ≤ mass μ a ρ L f := by
    have he : ∀ᵐ k ∂μ, ‖T (f k)‖ ≤ 1 * ‖f k‖ :=
      ae_of_all _ fun k => (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
    simpa only [ENNReal.ofReal_one, one_mul] using
      mass_map_le (a := a) (ρ := ρ) (L := L) zero_le_one he
  exact ⟨⟨T.continuous.comp_aestronglyMeasurable hf.measurable, h.trans_lt hf.finite⟩, h⟩

/-- The multiplier of λ∂ₓ, with the positive sign from inversion. -/
def dX (L : ℝ) (f : ℝ → X) (k : ℝ) : X := (↑(k*L) * Complex.I) • f k

omit [CompleteSpace X] in
theorem measurable_dX (hf : AEStronglyMeasurable f μ) (L : ℝ) :
    AEStronglyMeasurable (dX L f) μ := by
  unfold dX
  exact AEStronglyMeasurable.smul (by fun_prop) hf

omit [CompleteSpace X] in
theorem norm_dX (hL : 0 ≤ L) (f : ℝ → X) (k : ℝ) :
    ‖dX L f k‖ = L * |k| * ‖f k‖ := by
  simp only [dX, norm_smul, norm_mul, Complex.norm_real, Complex.norm_I,
    Real.norm_eq_abs, abs_of_nonneg hL, mul_one]
  rw [mul_comm |k| L]

omit [CompleteSpace X] in
/-- The horizontal weight of order a+1 splits exactly into the
order-a norm and the order-a norm of the scaled derivative. -/
theorem mass_succ (hf : AEStronglyMeasurable f μ) (hL : 0 ≤ L) :
    mass μ (a+1) ρ L f = mass μ a ρ L f + mass μ a ρ L (dX L f) := by
  unfold mass
  have hm : AEMeasurable (fun k => ‖f k‖ₑ * joint a ρ L k) μ :=
    hf.eNorm.mul (measurable_joint a ρ L).aemeasurable
  rw [← lintegral_add_left' hm]
  apply lintegral_congr
  intro k
  have he : ‖dX L f k‖ₑ = horizontal L k * ‖f k‖ₑ := by
    rw [← ofReal_norm, norm_dX hL, ENNReal.ofReal_mul (by positivity), ofReal_norm]
    rfl
  rw [he, joint, pow_succ, mul_add, mul_one, mul_add, mul_add]
  unfold joint
  congr 1
  ac_rfl

omit [CompleteSpace X] in
theorem IsGraph.dx (hf : IsGraph μ (a+1) ρ L f) (hL : 0 ≤ L) :
    IsGraph μ a ρ L (dX L f) ∧ mass μ a ρ L (dX L f) ≤ mass μ (a+1) ρ L f := by
  have h : mass μ a ρ L (dX L f) ≤ mass μ (a+1) ρ L f := by
    rw [mass_succ hf.measurable hL]
    exact le_add_left le_rfl
  exact ⟨⟨measurable_dX hf.measurable _, h.trans_lt hf.finite⟩, h⟩

omit [CompleteSpace X] in
/-- Differentiation of the synthesized profile along x+λr, valid also
at λ=0 and at zero analytic radius. -/
theorem IsGraph.synth_deriv (hf : IsGraph μ (a+1) ρ L f)
    (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (x r : ℝ) :
    HasDerivAt (fun s => synth μ f (x + L*s)) (synth μ (dX L f) (x + L*r)) r := by
  let U := fun s k => Complex.exp (↑(k*(x+L*s)) * Complex.I) • f k
  let V := fun s k => Complex.exp (↑(k*(x+L*s)) * Complex.I) • dX L f k
  have hi : ∀ s, Integrable (U s) μ :=
    fun s => Push.integrable_phase (hf.integrable hρ) measurable_id (x+L*s)
  have hd := (hf.dx hL).1.integrable hρ
  have hi' : Integrable (V r) μ := Push.integrable_phase hd measurable_id (x+L*r)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := U) (F' := V)
    (s := univ) (x₀ := r) univ_mem (Eventually.of_forall fun s => (hi s).1)
    (hi r) hi'.1 ?_ hd.norm ?_).2
  · exact ae_of_all _ fun k s _ => by
      simp only [V, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  · refine ae_of_all _ fun k s _ => ?_
    have h : HasDerivAt (fun t => k * (x+L*t)) (k*L) s := by
      simpa using ((((hasDerivAt_id' s).const_mul L).const_add x).const_mul k)
    have he := (h.ofReal_comp.mul_const Complex.I).cexp.smul_const (f k)
    simpa only [U, V, dX, mul_smul] using he

/-- The graph product, with the explicit dependence on vertical order m. -/
theorem profile_product [SigmaFinite μ] (hm : (μ ∗ μ) ≪ μ)
    {E : Set ℝ} [CompactSpace E] {m : ℕ} {u v : ℝ → Jet E m}
    (hu : IsGraph μ a ρ L u) (hv : IsGraph μ a ρ L v) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) :
    ∃ H : ℝ → Jet E m, IsGraph μ a ρ L H ∧
      (∀ x, synth μ H x = prodCLM E m (synth μ u x) (synth μ v x)) ∧
      mass μ a ρ L H ≤ ENNReal.ofReal (2^(m+1)-1) * mass μ a ρ L u * mass μ a ρ L v :=
  product hm (prodCLM E m)
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) (norm_prodCLM_le E m) hu hv hρ hL

/-- A vertical derivative consumes only its own number of vertical
coordinates, without losing any part of the horizontal analytic radius. -/
theorem profile_derivative {E : Set ℝ} [CompactSpace E] {m : ℕ}
    {u : ℝ → Jet E m} (hu : IsGraph μ a ρ L u) {i n : ℕ} (hi : i+n ≤ m) :
    IsGraph μ a ρ L (fun k => derivativeCLM E m hi (u k)) ∧
      mass μ a ρ L (fun k => derivativeCLM E m hi (u k)) ≤ mass μ a ρ L u :=
  hu.contract (derivativeCLM E m hi) (norm_derivativeCLM_le E m hi)


omit [CompleteSpace X] in
/-- The multiplier for λ∂ₓ obeys the physical product rule for every
output profile of the preceding bilinear theorem. -/
theorem product_dX
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (B : X →L[ℂ] Y →L[ℂ] Z) {g : ℝ → Y} {H : ℝ → Z}
    (hf : IsGraph μ (a+1) ρ L f) (hg : IsGraph μ (a+1) ρ L g)
    (hH : IsGraph μ (a+1) ρ L H)
    (he : ∀ x, synth μ H x = B (synth μ f x) (synth μ g x))
    (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (x : ℝ) :
    synth μ (dX L H) x = B (synth μ (dX L f) x) (synth μ g x)
      + B (synth μ f x) (synth μ (dX L g) x) := by
  let A : X →L[ℝ] Y →L[ℝ] Z :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ Y Z ℝ ℝ).toContinuousLinearMap.comp
      (B.restrictScalars ℝ)
  have h₁ := hf.synth_deriv hρ hL x 0
  have h₂ := hg.synth_deriv hρ hL x 0
  have h₃ := hH.synth_deriv hρ hL x 0
  have h₄ := (A.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h₁).clm_apply h₂
  simp only [mul_zero, add_zero, he] at h₃
  simp only [Function.comp_apply, mul_zero, add_zero] at h₄
  exact h₃.unique h₄

omit [CompleteSpace X] in
/-- The horizontal increment bound at the physical displacement λr.
It does not divide by λ. -/
theorem IsGraph.horizontal_increment (hf : IsGraph μ (a+1) ρ L f)
    (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (x r : ℝ) :
    ‖synth μ f x - synth μ f (x - L*r)‖ ≤ (mass μ (a+1) ρ L f).toReal * |r| := by
  have he : ∀ s ∈ (univ : Set ℝ), HasDerivWithinAt
      (fun t => synth μ f (x + L*t)) (synth μ (dX L f) (x+L*s)) univ s :=
    fun s _ => (hf.synth_deriv hρ hL x s).hasDerivWithinAt
  have hb : ∀ s ∈ (univ : Set ℝ), ‖synth μ (dX L f) (x+L*s)‖ ≤ (mass μ (a+1) ρ L f).toReal :=
    fun s _ => ((hf.dx hL).1.synth_bound hρ (x+L*s)).trans
      (ENNReal.toReal_mono hf.finite.ne (hf.dx hL).2)
  have hi := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le he hb convex_univ
    (mem_univ (-r)) (mem_univ (0 : ℝ))
  simpa only [mul_zero, add_zero, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add,
    zero_add, Real.norm_eq_abs] using hi

end GsqgSingular.Horizontal.AnalyticGraph
