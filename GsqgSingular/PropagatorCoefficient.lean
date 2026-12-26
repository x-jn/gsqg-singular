module

public import GsqgSingular.PropagatorMoving

@[expose] public section

/-! # Continuous coefficients and L¹ source terms in ev:cont

A uniformly convergent family of continuous parameter paths on the
common horizon may be inserted into any continuous operator family.
The horizontal factor λ k acts on an L¹ source without any time
regularity assumption on that source.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set Filter MeasureTheory
open scoped Topology

variable {a b : ℝ} {I : Type*} {l : Filter I}
    {Z W E : Type*} [PseudoMetricSpace Z] [PseudoMetricSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pair simultaneous uniform limits with the same indexing filter. -/
theorem uniform_pair {f : ℝ → Z} {g : ℝ → W} {f' : I → ℝ → Z} {g' : I → ℝ → W}
    (hf : TendstoUniformlyOn f' f l (Icc a b)) (hg : TendstoUniformlyOn g' g l (Icc a b)) :
    TendstoUniformlyOn (fun i t => (f' i t,g' i t)) (fun t => (f t,g t)) l (Icc a b) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf ε hε,
    Metric.tendstoUniformlyOn_iff.mp hg ε hε] with i h₁ h₂ t ht
  rw [Prod.dist_eq]
  exact max_lt (h₁ _ ht) (h₂ _ ht)

def bundle {f : ℝ → Z} (hf : ContinuousOn f (Icc a b)) : C(Icc a b,Z) :=
  ⟨_,hf.domRestrict⟩

theorem bundle_tendsto {f : ℝ → Z} {f' : I → ℝ → Z}
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ i, ContinuousOn (f' i) (Icc a b))
    (h : TendstoUniformlyOn f' f l (Icc a b)) :
    Tendsto (fun i => bundle (hf' i)) l (𝓝 (bundle hf)) :=
  ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp h)

/-- Postcomposition by a continuous operator family on a compact time horizon. -/
theorem uniform_postcomp {f : ℝ → Z} {f' : I → ℝ → Z} {g : Z → W}
    (hg : Continuous g) (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ i, ContinuousOn (f' i) (Icc a b))
    (h : TendstoUniformlyOn f' f l (Icc a b)) :
    TendstoUniformlyOn (fun i t => g (f' i t)) (fun t => g (f t)) l (Icc a b) := by
  let G : C(Z,W) := ⟨g,hg⟩
  have hu := (G.continuous_postcomp.tendsto (bundle hf)).comp (bundle_tendsto hf hf' h)
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp hu)

omit [NormedSpace ℝ E] in
theorem integral_tendsto_of_uniform {f : ℝ → E} {f' : I → ℝ → E} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ i, ContinuousOn (f' i) (Icc a b))
    (h : TendstoUniformlyOn f' f l (Icc a b)) :
    Tendsto (fun i => ∫ r in a..b, ‖f r - f' i r‖) l (𝓝 0) := by
  have hu := ((tendsto_const_nhds (x := bundle hf)).dist (bundle_tendsto hf hf' h)).const_mul (b-a)
  rw [dist_self,mul_zero] at hu
  refine squeeze_zero (fun _ => intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _))
    (fun i => ?_) hu
  have hle (r : ℝ) (hr : r ∈ Icc a b) :
      ‖f r - f' i r‖ ≤ dist (bundle hf) (bundle (hf' i)) := by
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist (f := bundle hf) (g := bundle (hf' i)) ⟨r,hr⟩
  have h₁ := intervalIntegral.integral_mono_on hab
    ((hf.sub (hf' i)).norm.intervalIntegrable_of_Icc (μ := volume) hab)
    (intervalIntegrable_const (c := dist (bundle hf) (bundle (hf' i)))) hle
  simpa only [intervalIntegral.integral_const,smul_eq_mul,Pi.sub_apply] using h₁

/-- Multiplying L¹ sources by uniform approximants to λ k. -/
theorem scaled_integral_tendsto {F : ℝ → E} {F' : I → ℝ → E}
    {κ : ℝ → ℝ} {κ' : I → ℝ → ℝ} (hab : a ≤ b)
    (hκ : ContinuousOn κ (Icc a b)) (hκ' : ∀ i, ContinuousOn (κ' i) (Icc a b))
    (hF : IntervalIntegrable F volume a b)
    (hF' : ∀ i, IntervalIntegrable (F' i) volume a b)
    (hu : TendstoUniformlyOn κ' κ l (Icc a b))
    (hf : Tendsto (fun i => ∫ r in a..b, ‖F r - F' i r‖) l (𝓝 0)) :
    Tendsto (fun i => ∫ r in a..b, ‖κ r • F r - κ' i r • F' i r‖) l (𝓝 0) := by
  have hd := bundle_tendsto hκ hκ' hu
  have h := (((tendsto_const_nhds (x := bundle hκ)).dist hd).mul_const
    (∫ r in a..b, ‖F r‖)).add (hd.norm.mul hf)
  simp only [dist_self,zero_mul,mul_zero,add_zero] at h
  refine squeeze_zero (fun _ => intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _))
    (fun i => ?_) h
  have hi := hF.norm.const_mul (dist (bundle hκ) (bundle (hκ' i)))
  have hj := (hF.sub (hF' i)).norm.const_mul ‖bundle (hκ' i)‖
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi hj]
  have h₁ := hF.continuousOn_smul (f := κ) (by rw [uIcc_of_le hab]; exact hκ)
  have h₂ := (hF' i).continuousOn_smul (f := κ' i) (by rw [uIcc_of_le hab]; exact hκ' i)
  refine intervalIntegral.integral_mono_on hab (h₁.sub h₂).norm (hi.add hj) ?_
  intro r hr
  have hdist : ‖κ r - κ' i r‖ ≤ dist (bundle hκ) (bundle (hκ' i)) := by
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist (f := bundle hκ) (g := bundle (hκ' i)) ⟨r,hr⟩
  have hnorm : ‖κ' i r‖ ≤ ‖bundle (hκ' i)‖ := (bundle (hκ' i)).norm_coe_le_norm ⟨r,hr⟩
  calc
    _ = ‖(κ r - κ' i r) • F r + κ' i r • (F r - F' i r)‖ := by
      rw [sub_smul,smul_sub,sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by
      rw [norm_smul,norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_right hdist (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)))

/-- Composition in the (κ,B) variables. The operator is needed only
on the closed half-plane κ ≥ 0. -/
theorem uniform_band {f : ℝ → ℝ × ℝ} {f' : I → ℝ → ℝ × ℝ} {g : ℝ × ℝ → W}
    (hg : ContinuousOn g {z | 0 ≤ z.1}) (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ i, ContinuousOn (f' i) (Icc a b))
    (hn : ∀ t ∈ Icc a b, 0 ≤ (f t).1) (hn' : ∀ i, ∀ t ∈ Icc a b, 0 ≤ (f' i t).1)
    (h : TendstoUniformlyOn f' f l (Icc a b)) :
    TendstoUniformlyOn (fun i t => g (f' i t)) (fun t => g (f t)) l (Icc a b) := by
  let clamp (z : ℝ × ℝ) := (max 0 z.1,z.2)
  have hc : Continuous clamp := by unfold clamp; fun_prop
  have hu := uniform_postcomp (hg.comp_continuous hc (fun z => show 0 ≤ max 0 z.1 from le_max_left _ _)) hf hf' h
  refine (hu.congr_right ?_).congr (.of_forall fun i => ?_)
  · intro t ht
    simp only [Function.comp_apply,clamp,max_eq_right (hn t ht)]
  · intro t ht
    simp only [Function.comp_apply,clamp,max_eq_right (hn' i t ht)]

/-- Both the frequency and the coefficient λ may vary. -/
theorem uniform_harmonic {lam : ℝ → ℝ} {lam' : I → ℝ → ℝ} {k : ℝ} {k' : I → ℝ}
    (hc : ContinuousOn lam (Icc a b)) (hc' : ∀ i, ContinuousOn (lam' i) (Icc a b))
    (hl : TendstoUniformlyOn lam' lam l (Icc a b)) (hk : Tendsto k' l (𝓝 k)) :
    TendstoUniformlyOn (fun i r => lam' i r * k' i) (fun r => lam r * k) l (Icc a b) :=
  uniform_postcomp (g := fun z : ℝ × ℝ => z.1 * z.2) (by fun_prop)
    (hc.prodMk continuousOn_const) (fun i => (hc' i).prodMk continuousOn_const)
    (uniform_pair hl (hk.tendstoUniformlyOn_const _))

end GsqgSingular.Propagator
