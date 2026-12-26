/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandThreshold
public import GsqgSingular.BandHilbert

@[expose] public section

/-!
# Continuous symmetric forms on the strip Hilbert space

The functions are now identified almost everywhere. The Schur estimate
and the bilinear representation are both proved from the integral kernels.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace
namespace GsqgSingular.Band

abbrev Space (ν : Measure ℝ) := Lp ℝ 2 ν

variable {q R ε k B η : ℝ} {ν : Measure ℝ} {f g : ℝ → ℝ}

theorem mass_space (x : Space ν) : mass ν x = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, mass]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem mass_toLp (hf : MemLp f 2 ν) : mass ν f = ‖hf.toLp f‖ ^ 2 := by
  rw [← mass_space]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ he => congrArg (· ^ 2) he.symm)

variable [IsProbabilityMeasure ν]

def e (ν : Measure ℝ) [IsProbabilityMeasure ν] : Space ν :=
  (memLp_const (μ := ν) (p := 2) (1:ℝ)).toLp (fun _ => 1)

theorem e_ae (ν : Measure ℝ) [IsProbabilityMeasure ν] : e ν =ᵐ[ν] (fun _ => (1:ℝ)) :=
  MemLp.coeFn_toLp _

theorem mean_space (x : Space ν) : mean ν x = ⟪e ν,x⟫_ℝ := by
  rw [mean, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [e_ae ν] with y hy
  rw [hy]
  simp

theorem mean_toLp (hf : MemLp f 2 ν) : mean ν f = ⟪e ν,hf.toLp f⟫_ℝ := by
  rw [← mean_space]
  exact integral_congr_ae hf.coeFn_toLp.symm

omit [IsProbabilityMeasure ν] in
theorem form_congr (q k B η : ℝ) (h : f =ᵐ[ν] g) :
    form ν q k B η f = form ν q k B η g := by
  have hy : Y ν f = Y ν g := by
    refine integral_congr_ae ?_
    filter_upwards [h] with y he
    rw [he]
  rw [form, form, hy]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp h,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp h] with w h₁ h₂
  simp only [Function.comp_apply] at h₁ h₂
  simp only [pair, dif, cross, h₁, h₂]

private theorem weighted_bound (s : Scales q R ε) (p : Profile ε ν) {M : ℝ}
    (hM : ∀ y ∈ I ε, Integrable (fun z => base q |y-z|) ν ∧
      (∫ z, base q |y-z| ∂ν) ≤ M) (hf : MemLp f 2 ν) :
    ∫ w, base q (a w) * dif f w ∂ν.prod ν ≤ 2 * M * mass ν f := by
  let F (w : ℝ × ℝ) := base q (a w) * f w.1 ^ 2
  have hF : Integrable F (ν.prod ν) := weighted_fst s p hf
  have h₁ : ∫ w, F w ∂ν.prod ν ≤ M * mass ν f := by
    rw [integral_prod F hF, mass, ← integral_const_mul]
    refine integral_mono_ae hF.integral_prod_left (hf.integrable_sq.const_mul _) ?_
    filter_upwards [p.strip] with y hy
    change (∫ z, base q |y-z| * f y ^ 2 ∂ν) ≤ M * f y ^ 2
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hM y hy).2 (sq_nonneg _)
  have hs : Integrable (fun w => F w.swap) (ν.prod ν) := hF.swap
  have h₂ : ∫ w, base q (a w) * dif f w ∂ν.prod ν ≤ ∫ w, F w + F w.swap ∂ν.prod ν := by
    refine integral_mono (weighted_dif s p hf) (hF.add hs) fun w => ?_
    change base q (a w) * dif f w ≤ F w + F w.swap
    have he : a w.swap = a w := abs_sub_comm _ _
    unfold F
    rw [he, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (base_nonneg s.exponent (a_nonneg w))
    change (f w.1 - f w.2) ^ 2 / 2 ≤ f w.1 ^ 2 + f w.2 ^ 2
    nlinarith [sq_nonneg (f w.1 + f w.2)]
  rw [integral_add hF hs, integral_prod_swap] at h₂
  linarith

private theorem pair_abs (s : Scales q R ε) (k η : ℝ) (f : ℝ → ℝ)
    {w : ℝ × ℝ} (hw : w.1 ∈ I ε ∧ w.2 ∈ I ε) :
    |pair q k η f w| ≤ base q (a w) * dif f w +
      (2 * d q + (L q k 0 + |η| * d q)) * av f w := by
  have hd : dif f w ≤ 2 * av f w := by
    unfold av dif
    nlinarith [sq_nonneg (f w.1 + f w.2)]
  have hc : |cross f w| ≤ av f w := by
    rw [abs_le]
    constructor <;> linarith only [hd, dif_nonneg f w, dif_eq f w]
  have hr := (s.geom hw).2.2.1
  have hn := dif_nonneg f w
  rw [pair]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
  rw [abs_of_nonneg (mul_nonneg (base_nonneg s.exponent (a_nonneg w)) hn),
    abs_of_nonneg (mul_nonneg (base_nonneg s.exponent (zero_le_one.trans hr)) hn), abs_mul]
  have hg := gain_bound s k η hw
  rw [Real.norm_eq_abs] at hg
  have h₁ := mul_le_mul (base_upper s.exponent hr) hd hn (d_pos s.exponent).le
  have h₂ := mul_le_mul hg hc (abs_nonneg _) ((abs_nonneg _).trans hg)
  linarith only [h₁,h₂]

theorem form_bound (s : Scales q R ε) (p : Profile ε ν) (k B η : ℝ) :
    ∃ C : ℝ, ∀ f : ℝ → ℝ, MemLp f 2 ν → |form ν q k B η f| ≤ C * mass ν f := by
  obtain ⟨M, hM⟩ := row_bound s p
  let A := 2 * d q + (L q k 0 + |η| * d q)
  refine ⟨|B| * (5/4) + 2 * M + A, fun f hf => ?_⟩
  have hw := weighted_dif s p hf
  have ha := (av_integrable hf).const_mul A
  have hi := integral_mono_ae (pair_integrable s p hf k η).abs (hw.add ha)
    (p.pairs.mono fun _ h => pair_abs s k η f h)
  simp only [Pi.add_apply] at hi
  rw [integral_add hw ha, integral_const_mul, integral_av hf] at hi
  obtain ⟨hy, hy'⟩ := Y_bounds s p hf
  have hy₀ := (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (mass_nonneg ν f)).trans hy
  rw [form]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hy₀]
  have hb := abs_integral_le_integral_abs (μ := ν.prod ν) (f := pair q k η f)
  linarith only [hb, hi, weighted_bound s p hM hf, mul_le_mul_of_nonneg_left hy' (abs_nonneg B)]

private theorem integral_poly {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {x y z w : X → ℝ} {t : ℝ} (hx : Integrable x μ) (hy : Integrable y μ)
    (hz : Integrable z μ) (he : ∀ u, w u = x u + t * (z u - x u - y u) + t ^ 2 * y u) :
    ∫ u, w u ∂μ = (∫ u, x u ∂μ) + t *
      ((∫ u, z u ∂μ) - (∫ u, x u ∂μ) - (∫ u, y u ∂μ)) + t ^ 2 * ∫ u, y u ∂μ := by
  simp_rw [he]
  have hw := (hz.sub' hx).sub' hy
  have hh : Integrable (fun u => x u + t * (z u - x u - y u)) μ := hx.add (hw.const_mul t)
  rw [integral_add hh (hy.const_mul _)]
  rw [integral_add hx (hw.const_mul t), integral_const_mul, integral_const_mul,
    integral_sub (hz.sub' hx) hy, integral_sub hz hx]

private theorem form_poly_fun (s : Scales q R ε) (p : Profile ε ν)
    (k B η : ℝ) (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (t : ℝ) :
    form ν q k B η (f + t • g) = form ν q k B η f +
      t * (form ν q k B η (f+g) - form ν q k B η f - form ν q k B η g) +
      t ^ 2 * form ν q k B η g := by
  have hy := integral_poly (w := fun y => y * (f + t • g) y ^ 2) (t := t)
    (Y_integrable s p hf) (Y_integrable s p hg) (Y_integrable s p (hf.add hg))
    (by intro y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
  have hp := integral_poly (w := pair q k η (f + t • g)) (t := t)
    (pair_integrable s p hf k η) (pair_integrable s p hg k η)
    (pair_integrable s p (hf.add hg) k η)
    (by intro w; simp only [pair, cross, dif, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
  unfold form Y
  rw [hy, hp]
  ring

theorem form_poly (s : Scales q R ε) (p : Profile ε ν) (k B η : ℝ) :
    Hilbert.Poly (fun x : Space ν => form ν q k B η x) := by
  intro x y t
  have h : ⇑(x + t • y) =ᵐ[ν] (⇑x + t • ⇑y) := by
    filter_upwards [Lp.coeFn_add x (t • y), Lp.coeFn_smul t y] with z hz ht
    simp only [hz, Pi.add_apply, Pi.smul_apply, ht]
  dsimp only
  rw [form_congr _ _ _ _ h, form_congr _ _ _ _ (Lp.coeFn_add x y)]
  exact form_poly_fun s p k B η (Lp.memLp x) (Lp.memLp y) t

theorem form_bilinear (s : Scales q R ε) (p : Profile ε ν) (k B η : ℝ) :
    ∃ A : Hilbert.Bilin (Space ν), Hilbert.Symm A ∧ ∀ x : Space ν, A x x = form ν q k B η x := by
  obtain ⟨C,hC⟩ := form_bound s p k B η
  refine (form_poly s p k B η).represent (C := C) fun x => ?_
  rw [← mass_space]
  exact hC _ (Lp.memLp x)

/-- Canonical weak action of the actual strip form, with no parameter choices. -/
def weak (ν : Measure ℝ) (q k B η : ℝ) (x y : Space ν) :=
  Hilbert.polar (fun z : Space ν => form ν q k B η z) x y

omit [IsProbabilityMeasure ν] in
theorem weak_eq {A : Hilbert.Bilin (Space ν)} (hs : Hilbert.Symm A)
    (he : ∀ x : Space ν, A x x = form ν q k B η x) (x y : Space ν) :
    weak ν q k B η x y = A x y := by
  dsimp only [weak, Hilbert.polar]
  rw [← he, ← he, ← he, map_add A x y, add_apply, map_add, map_add, hs y x]
  ring

end GsqgSingular.Band
