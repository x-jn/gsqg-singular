/- Jianuo Xu, 2026. CC BY 4.0.
   The inverse-transform calculation follows Gsqg/StarProduct.lean,
   https://github.com/x-jn/gsqg-blowup, commit 5315524442723829cee65b04dccfa85617ac1f0a.
   This version takes independent input measures and total-order weights. -/
module

public import GsqgSingular.Horizontal.WeightedPush
public import GsqgSingular.Horizontal.Banach

@[expose] public section

/-!
# Fourier multiplication with the supremum in time inside the integral

One output works for every time, horizontal point and vertical derivative.
The two factors may use different positive time weights. In particular
the estimate applies to the product of a background and a small
correction, using the correction's own weight on the output.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Horizontal
open VerticalJet StarProduct

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {E : Set ℝ} [CompactSpace E] {m : ℕ}

/-- Product of the two compatible derivative arrays at each time. -/
def pathProd (u v : C(T, Jet E m)) : C(T, Jet E m) :=
  ⟨fun t => prodCLM E m (u t) (v t),
    ((prodCLM E m).continuous.comp u.continuous).clm_apply v.continuous⟩

theorem pathProd_continuous :
    Continuous (fun z : C(T, Jet E m) × C(T, Jet E m) => pathProd z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((prodCLM E m).continuous.comp
    (continuous_fst.fst.eval continuous_snd)).clm_apply
    (continuous_fst.snd.eval continuous_snd)

namespace Weights

variable {W U V : Weights T}

/-- Admissibility of the three weights for multiplication. -/
structure ProductWeights (W U V : Weights T) : Prop where
  left_scale : ∀ t, W.ω t ≤ U.ω t
  right_scale : ∀ t, W.ω t ≤ V.ω t
  left_radius : ∀ t, W.ρ t ≤ U.ρ t
  right_radius : ∀ t, W.ρ t ≤ V.ρ t
  time : ∀ t, U.w t * V.w t ≤ W.w t

omit [CompactSpace T] in
theorem ProductWeights.factor_add (p : W.ProductWeights U V) (k l : ℝ) (t : T) :
    W.factor (k+l) t ≤ U.factor k t * V.factor l t := by
  rw [factor, factor, factor, div_mul_div_comm, ← Real.exp_add]
  refine div_le_div₀ (Real.exp_pos _).le ?_ (mul_pos (U.w_pos _) (V.w_pos _)) (p.time t)
  apply Real.exp_monotone
  refine (mul_le_mul_of_nonneg_left (abs_add_le k l) (W.ρ_nonneg t)).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (p.left_radius t) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (p.right_radius t) (abs_nonneg _))

theorem ProductWeights.envelope_prod (p : W.ProductWeights U V) (k l : ℝ)
    (u v : C(T, Jet E m)) :
    W.envelope (k+l) (pathProd u v) ≤
      (2^(m+1)-1) * U.envelope k u * V.envelope l v := by
  have hc : 0 ≤ (2 : ℝ)^(m+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hu := U.envelope_nonneg k u
  have hv := V.envelope_nonneg l v
  refine W.envelope_le _ _ (by positivity) fun t => ?_
  have hω := (W.ω_pos t).le
  have hb : A (W.ω t) (k+l) (pathProd u v t) ≤
      (2^(m+1)-1) * A (U.ω t) k (u t) * A (V.ω t) l (v t) := by
    refine (A_prod hω k l (u t) (v t)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (A_mono hω (p.left_scale t) _ _) hc)
      (A_mono hω (p.right_scale t) _ _) (A_nonneg hω _ _)
      (mul_nonneg hc (A_nonneg (U.ω_pos t).le _ _))
  refine (mul_le_mul (p.factor_add k l t) hb (A_nonneg hω _ _)
    (mul_nonneg (U.factor_pos _ _).le (V.factor_pos _ _).le)).trans ?_
  rw [mul_mul_mul_comm, mul_left_comm (U.factor k t)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (U.le_envelope _ _ t) hc) (V.le_envelope _ _ t)
    (mul_nonneg (V.factor_pos _ _).le (A_nonneg (V.ω_pos t).le _ _)) (mul_nonneg hc hu)

variable {μ ν η : Measure ℝ} [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite η]
    {f g : ℝ → C(T, Jet E m)}

omit [SigmaFinite η] in
private theorem synth_bilinear {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {f g G : ℝ → C(T,X)} {M : ℝ × ℝ → C(T,X)}
    (B : X →L[ℂ] X →L[ℂ] X) (hf : Integrable f μ) (hg : Integrable g ν)
    (hi : Integrable M (μ.prod ν))
    (hM : ∀ z t, M z t = B (f z.1 t) (g z.2 t))
    (ht : ∀ φ : ℝ → ℂ, Measurable φ → (∀ k, ‖φ k‖ ≤ 1) →
      (∫ z, φ (z.1+z.2) • M z ∂μ.prod ν) = ∫ k, φ k • G k ∂η)
    (x : ℝ) (t : T) : synth η G x t = B (synth μ f x t) (synth ν g x t) := by
  have he := ht (fun k => Complex.exp (↑(k*x) * Complex.I)) (by fun_prop)
    (fun k => (Complex.norm_exp_ofReal_mul_I (k*x)).le)
  have hMx := Push.integrable_phase (S := fun z => z.1 + z.2) hi measurable_add x
  have hfx := Push.integrable_phase (S := fun k => k) hf measurable_id x
  have hgx := Push.integrable_phase (S := fun k => k) hg measurable_id x
  unfold synth
  rw [← he, ContinuousMap.integral_apply hMx, ContinuousMap.integral_apply hfx,
    ContinuousMap.integral_apply hgx]
  let L := ContinuousMap.evalCLM ℂ (M := X) t
  refine Eq.trans ?_ (integral_prod_bilin B
    (L.integrable_comp hfx) (L.integrable_comp hgx))
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change Complex.exp (↑((z.1 + z.2)*x) * Complex.I) • M z t =
    B (Complex.exp (↑(z.1*x) * Complex.I) • f z.1 t)
      (Complex.exp (↑(z.2*x) * Complex.I) • g z.2 t)
  simp only [hM, add_mul, Complex.ofReal_add, Complex.exp_add, map_smul, mul_smul]
  rw [smul_comm]
  rfl

omit [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite η] in
private theorem operation_measurable {X : Type*} [TopologicalSpace X] {f g : ℝ → X}
    (P : X → X → X) (hp : Continuous (Function.uncurry P))
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν) :
    AEStronglyMeasurable (fun z : ℝ × ℝ => P (f z.1) (g z.2)) (μ.prod ν) :=
  hp.comp_aestronglyMeasurable₂ hf.comp_fst hg.comp_snd

set_option maxHeartbeats 400000 in
omit [SigmaFinite η] in
private theorem pathProd_synth {G : ℝ → C(T, Jet E m)}
    (hf : Integrable f μ) (hg : Integrable g ν)
    (hi : Integrable (fun z : ℝ × ℝ => pathProd (f z.1) (g z.2)) (μ.prod ν))
    (ht : ∀ φ : ℝ → ℂ, Measurable φ → (∀ k, ‖φ k‖ ≤ 1) →
      (∫ z, φ (z.1+z.2) • pathProd (f z.1) (g z.2) ∂μ.prod ν) = ∫ k, φ k • G k ∂η) :
    ∀ (x : ℝ) (t : T), synth η G x t =
        prodCLM E m (synth μ f x t) (synth ν g x t) :=
  synth_bilinear (X := Jet E m) (μ := μ) (ν := ν) (η := η)
    (f := f) (g := g) (M := fun z => pathProd (f z.1) (g z.2)) (G := G)
    (prodCLM E m) hf hg hi (fun _ _ => rfl) ht

omit [SigmaFinite η] in
private theorem product_majorant {C : ℝ} (hC : 0 ≤ C) (hf : U.Finite μ f)
    (hg : V.Finite ν g) :
    ENNReal.ofReal (∫ z, C * U.envelope z.1 (f z.1) * V.envelope z.2 (g z.2) ∂μ.prod ν) =
    ENNReal.ofReal C * U.mass μ f * V.mass ν g := by
  have hn : 0 ≤ ∫ k, U.envelope k (f k) ∂μ := integral_nonneg fun k => U.envelope_nonneg _ _
  rw [integral_prod_mul (μ := μ) (ν := ν) (fun k => C * U.envelope k (f k))
      (fun k => V.envelope k (g k)), integral_const_mul,
    ENNReal.ofReal_mul (mul_nonneg hC hn), ENNReal.ofReal_mul hC, hf.mass_eq, hg.mass_eq]

set_option maxHeartbeats 500000 in
/-- Mixed, Lebesgue and lattice products, with an arbitrary common
output reference measure dominating the convolution. -/
theorem product (hac : (μ ∗ ν) ≪ η) (p : W.ProductWeights U V)
    (hf : U.Finite μ f) (hg : V.Finite ν g) :
    ∃ G : ℝ → C(T, Jet E m), W.Finite η G ∧
      (∀ (x : ℝ) (t : T), synth η G x t =
        prodCLM E m (synth μ f x t) (synth ν g x t)) ∧
      W.mass η G ≤ ENNReal.ofReal (2^(m+1)-1) * U.mass μ f * V.mass ν g := by
  let C : ℝ := 2^(m+1)-1
  have hC : 0 ≤ C := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  let S := fun z : ℝ × ℝ => z.1+z.2
  let M := fun z : ℝ × ℝ => pathProd (f z.1) (g z.2)
  let B := fun z : ℝ × ℝ => C * U.envelope z.1 (f z.1) * V.envelope z.2 (g z.2)
  have hB : Integrable B (μ.prod ν) := (hf.envelope.const_mul C).mul_prod hg.envelope
  have hM : AEStronglyMeasurable M (μ.prod ν) :=
    operation_measurable pathProd pathProd_continuous hf.measurable hg.measurable
  have hb : ∀ᵐ z ∂μ.prod ν, W.envelope (S z) (M z) ≤ B z :=
    ae_of_all _ fun z => p.envelope_prod z.1 z.2 (f z.1) (g z.2)
  have hac' : (μ.prod ν).map S ≪ η := hac
  obtain ⟨G,hG,ht,_,hm⟩ := push (W := W) (S := S) (μ := μ.prod ν) (ν := η)
    measurable_add hac' hM hB hb
  exact ⟨G, hG, pathProd_synth hf.integrable hg.integrable
    (integrable_of_envelope_le hM hB hb) ht, hm.trans_eq (product_majorant hC hf hg)⟩

/-- The multiplication estimate directly on the complete spaces. -/
theorem product_space (hac : (μ ∗ ν) ≪ η) (p : W.ProductWeights U V)
    (u : U.Space μ E m) (v : V.Space ν E m) :
    ∃ a : W.Space η E m, (∀ (x : ℝ) (t : T), synth η (coeff a) x t =
        prodCLM E m (synth μ (coeff u) x t) (synth ν (coeff v) x t)) ∧
      ‖a‖ ≤ (2^(m+1)-1) * ‖u‖ * ‖v‖ := by
  obtain ⟨G,hG,he,hb⟩ := product hac p (finite_coeff u) (finite_coeff v)
  refine ⟨hG.toSpace, ?_, ?_⟩
  · intro x t
    have h : synth η (coeff hG.toSpace) x = synth η G x :=
      integral_congr_ae ((coeff_toSpace hG).mono fun k hk => by dsimp only; rw [hk])
    rw [h, he]
  · have hc : 0 ≤ (2 : ℝ)^(m+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    rw [mass_coeff, mass_coeff, ← norm_toSpace hG,
      ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (mul_nonneg hc (norm_nonneg _))] at hb
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb

end Weights
end GsqgSingular.Horizontal
