/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszLinearBounds
public import GsqgSingular.BandSmoothCenter
public import GsqgSingular.GraphLevelLipschitz
public import GsqgSingular.PeriodicYoungSymmetry

@[expose] public section

/-!
# Sign of the periodic harmonic at the center

Positivity of the periodized Green kernel gives the same lower bound
as its central image. No estimate of the remote images is needed for
this sign.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace GsqgSingular.Riesz
open GraphLevel (signedDensity signedDensity_odd)

variable {α L k c ε R q : ℝ} {φ : ℝ → ℝ} {e F : ℝ → ℂ}

theorem periodicBlock_even (q L k y : ℝ) :
    periodicBlock q L k (-y) = periodicBlock q L k y := by
  unfold periodicBlock periodFold
  rw [← (Equiv.neg ℤ).tsum_eq (fun j : ℤ => block q k (-y+(j:ℝ)*L))]
  refine tsum_congr fun j => ?_
  simp only [Equiv.neg_apply,Int.cast_neg,neg_mul,← neg_add,block,abs_neg]

theorem periodicBlock_dom (hq : q ∈ Ioo (0:ℝ) 1) (hL : 10 < L) (hk : 0 < k) (y : ℝ) :
    Band.G q k |y| ≤ periodicBlock q L k y := by
  have h := (block_summable hq hk.ne' hL y).of_norm.le_tsum 0
    (fun _ _ => block_nonneg hq _ _)
  simpa only [Int.cast_zero,zero_mul,add_zero,periodicBlock,periodFold,block,abs_of_pos hk] using h

theorem profileMode_real (hr : ∀ y, F (-y) = conj (F y)) (α L k : ℝ) :
    modeIm α L k F 0 = 0 := by
  have h : profileMode α L k F 0 = conj (profileMode α L k F 0) := by
    unfold profileMode
    conv_lhs =>
      rw [PeriodicYoung.integral_reflect (μ:=volume) (A:=segment L)
        (Measure.measurePreserving_neg _) (fun x => by simp only [segment,mem_Icc,← abs_le,abs_neg])]
    rw [← integral_conj]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [zero_sub,neg_neg,zero_sub,periodicBlock_even,hr y,map_mul,Complex.conj_ofReal]
  have ht := congrArg Complex.im h
  rw [Complex.conj_im] at ht
  unfold modeIm
  linarith

theorem signedDensity_segment (hL : 10 < L) (he : ε ≤ 1/10) (p : Band.Bump ε φ) :
    (∫ y in segment L, |signedDensity φ y|) = 2 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,GraphLevel.signedDensity_mass p he]
  intro y hy
  have hy' : 5/4 ≤ |y| := by
    by_contra! h
    exact hy (abs_le.mp (by linarith : |y| ≤ L/2))
  rw [← derivative_eq_signed p]
  dsimp only
  rw [b'_supported he p y hy',abs_zero]

theorem graph_center_lower (ha : 1 < α) (hu : α < 2) (hL : 10 < L)
    (s : Band.Scales (α-1) R ε) (p : Band.Bump ε φ) (hk : 0 < k) (hR : k ≤ R)
    (hc : ContDiff ℝ ∞ (graphProduct φ e))
    (hr : ∀ y, signedDensity φ y ≠ 0 → e (-y) = -conj (e y))
    (hpos : 0 < c) (hmin : ∀ y ∈ Band.I ε, c ≤ (e y).re) :
    0 < 2 * Band.G (α-1) R 2 * c ∧
    2 * Band.G (α-1) R 2 * c ≤ modeRe α L k (graphDensity φ L e) 0 := by
  let F := graphDensity φ L e
  let g := Band.G (α-1) R 2
  have hg : 0 < g := Band.positive_G s.exponent R (by norm_num)
  have hp := graphDensity_symmetry hL s.thin p hr
  have he (x : ℝ) (hx : 0 ≤ x) (hw : x ≤ L/2) :
      g*c*|signedDensity φ x| ≤ periodicBlock (α-1) L k x * (F x).re := by
    have hd : signedDensity φ x = φ x^2 := by
      rw [signedDensity,p.left_zero s.thin (neg_nonpos.mpr hx)]
      ring
    rw [show F x = graphProduct φ e x from graphDensity_cell hL s.thin p e
      (by rwa [abs_of_nonneg hx]),graphProduct,Complex.re_ofReal_mul,hd,
      abs_of_nonneg (sq_nonneg _)]
    by_cases hx' : φ x = 0
    · simp [hx']
    have hi : x ∈ Band.I ε := by
      obtain ⟨h₁,h₂⟩ := abs_lt.mp ((p.active x).mp hx')
      exact ⟨by linarith,by linarith⟩
    have h₁ : g ≤ periodicBlock (α-1) L k x := by
      refine (Band.center_kernel s hk.le hR hi).1.trans ?_
      simpa only [abs_of_nonneg hx] using periodicBlock_dom s.exponent hL hk x
    rw [mul_assoc,mul_comm c]
    exact mul_le_mul h₁ (mul_le_mul_of_nonneg_left (hmin x hi) (sq_nonneg _))
      (by positivity) (hg.le.trans h₁)
  have hile (y : ℝ) (hy : y ∈ segment L) :
      g*c*|signedDensity φ y| ≤ ((periodicBlock (α-1) L k (0-y):ℂ) * F y).re := by
    rw [Complex.re_ofReal_mul,zero_sub,periodicBlock_even]
    rcases le_total 0 y with h|h
    · exact he y h hy.2
    have h' := he (-y) (neg_nonneg.mpr h) (by linarith [hy.1])
    simpa only [F,signedDensity_odd,abs_neg,periodicBlock_even,hp,Complex.conj_re] using h'
  have hi := profileMode_integrable ha hu (show 0 < L by linarith) hk.ne'
    (graphDensity_smooth hL s.thin p hc).continuous 0
  have hφ : Integrable (signedDensity φ) := p.integrable.sub p.integrable.comp_neg
  have h := setIntegral_mono_on (hφ.abs.integrableOn.const_mul (g*c)) hi.re
    measurableSet_Icc hile
  rw [integral_const_mul,signedDensity_segment hL s.thin p,integral_re hi] at h
  change 0 < 2*g*c ∧ 2*g*c ≤ _
  refine ⟨by positivity,?_⟩
  rw [show 2*g*c = g*c*2 by ring]
  exact h

end GsqgSingular.Riesz
