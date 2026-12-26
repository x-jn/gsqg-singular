/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandMode
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section

/-!
# Recovering the frozen integral equation

The compensated form agrees with the original off-diagonal interaction.
In particular the weak eigenvectors solve the kernel equation almost
everywhere in the positive strip.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {q R ε k B η : ℝ} {ν : Measure ℝ} {f g : ℝ → ℝ}

def weight (q B : ℝ) (w : ℝ × ℝ) := B * w.1 + base q (a w) - base q (r w)
def kernel (q k η : ℝ) (w : ℝ × ℝ) := G q k (a w) + (η-1) * G q k (r w)
def row (q k B η : ℝ) (f : ℝ → ℝ) (w : ℝ × ℝ) :=
  weight q B w * f w.1 - kernel q k η w * f w.2
def action (ν : Measure ℝ) (q k B η : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  ∫ z, row q k B η f (y,z) ∂ν
def powerPair (q k B η : ℝ) (f g : ℝ → ℝ) (w : ℝ × ℝ) :=
  row q k B η f w * g w.1
def fullPair (q k B η : ℝ) (f : ℝ → ℝ) (w : ℝ × ℝ) :=
  B * ((w.1 * f w.1 ^ 2 + w.2 * f w.2 ^ 2) / 2) + pair q k η f w

theorem G_measurable (hq : q ∈ Ioo (0:ℝ) 1) (k : ℝ) : Measurable (G q k) := by
  unfold G
  exact Measurable.ite (measurableSet_singleton (0:ℝ)) measurable_const
    ((base_measurable _).sub (L_continuous hq k).measurable)

theorem Profile.null_singleton (p : Profile ε ν) (y : ℝ) : ν {y} = 0 := by
  obtain ⟨c,hc⟩ := p.dominated
  exact nonpos_iff_eq_zero.mp ((hc {y}).trans (by simp))

variable [IsProbabilityMeasure ν]

theorem Profile.separated (p : Profile ε ν) : ∀ᵐ w ∂ν.prod ν, w.1 ≠ w.2 := by
  apply (Measure.ae_prod_iff_ae_ae (p := fun w : ℝ × ℝ => w.1 ≠ w.2)
    (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  refine Eventually.of_forall fun y => ?_
  rw [ae_iff]
  change ν {z : ℝ | ¬ y ≠ z} = 0
  rw [show {z : ℝ | ¬ y ≠ z} = {y} by ext z; simp [eq_comm]]
  exact p.null_singleton y

private theorem weighted_test (s : Scales q R ε) (p : Profile ε ν) (C : ℝ) (hf : MemLp f 2 ν) :
    Integrable (fun w => (base q (a w) + C) * f w.1 ^ 2) (ν.prod ν) := by
  simp_rw [add_mul]
  exact (weighted_fst s p hf).add ((hf.integrable_sq.comp_fst ν).const_mul _)

private theorem weight_bound (s : Scales q R ε) (B : ℝ) {w : ℝ × ℝ}
    (hw : w.1 ∈ I ε ∧ w.2 ∈ I ε) :
    |weight q B w| ≤ base q (a w) + (|B| * (5/4) + d q) := by
  have hr := (s.geom hw).2.2.1
  have hq := s.exponent
  have hy := s.point hw.1
  unfold weight
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_of_nonneg (show 0 ≤ w.1 by linarith), abs_of_nonneg
    (base_nonneg hq (a_nonneg w)), abs_of_nonneg (base_nonneg hq (zero_le_one.trans hr))]
  linarith only [mul_le_mul_of_nonneg_left hy.2 (abs_nonneg B), base_upper hq hr]

private theorem kernel_bound (s : Scales q R ε) (k η : ℝ) {w : ℝ × ℝ}
    (hw : w.1 ∈ I ε ∧ w.2 ∈ I ε) :
    |kernel q k η w| ≤ base q (a w) + |η-1| * d q := by
  have hr := (s.geom hw).2.2.1
  have hq := s.exponent
  have h₁ : G q k (a w) ≤ base q (a w) := by
    obtain he | ha := (a_nonneg w).eq_or_lt
    · simp [← he, G, base]
    exact G_le_base hq _ ha
  have h₂ := (G_le_base hq k (zero_lt_one.trans_le hr)).trans (base_upper hq hr)
  unfold kernel
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (G_nonneg_zero hq k (a_nonneg w)),
    abs_of_nonneg (G_nonneg_zero hq k (zero_le_one.trans hr))]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))

private theorem bilinear_bound {A H C x y z : ℝ} (ha : |A| ≤ C) (hh : |H| ≤ C) :
    |(A*x-H*y)*z| ≤ C*x^2 + C*y^2 + C*z^2 := by
  have hc := (abs_nonneg _).trans ha
  rw [abs_mul]
  have h := mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
    (show |A*x| + |H*y| ≤ C*|x| + C*|y| by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hh (abs_nonneg _)))) (abs_nonneg z)
  refine h.trans ?_
  have h' : (|x| + |y|) * |z| ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
    nlinarith only [sq_nonneg (|x| - |z|), sq_nonneg (|y| - |z|),
      sq_nonneg x, sq_nonneg y, sq_abs x, sq_abs y, sq_abs z]
  linarith only [mul_le_mul_of_nonneg_left h' hc]

theorem power_integrable (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (hg : MemLp g 2 ν) (k B η : ℝ) : Integrable (powerPair q k B η f g) (ν.prod ν) := by
  let C := max (|B| * (5/4) + d q) (|η-1| * d q)
  have h₁ := weighted_test s p C hf
  have h₂ : Integrable (fun w => (base q (a w) + C) * f w.2 ^ 2) (ν.prod ν) := by
    simpa only [Function.comp_def, Prod.fst_swap, a, Prod.snd_swap, abs_sub_comm] using h₁.swap
  have h₃ := weighted_test s p C hg
  have hm : Measurable (weight q B) := by
    have hb := base_measurable q
    unfold weight a r
    fun_prop
  have hn : Measurable (kernel q k η) := by
    have hb := G_measurable s.exponent k
    unfold kernel a r
    fun_prop
  have hfi := hf.integrable (by norm_num)
  have hgi := hg.integrable (by norm_num)
  have he : AEStronglyMeasurable (powerPair q k B η f g) (ν.prod ν) :=
    ((hm.aestronglyMeasurable.mul (hfi.comp_fst ν).1).sub
      (hn.aestronglyMeasurable.mul (hfi.comp_snd ν).1)).mul (hgi.comp_fst ν).1
  refine ((h₁.add h₂).add h₃).mono' he ?_
  filter_upwards [p.pairs] with w hw
  rw [Real.norm_eq_abs]
  exact bilinear_bound ((weight_bound s B hw).trans
    (add_le_add le_rfl (le_max_left _ _))) ((kernel_bound s k η hw).trans
    (add_le_add le_rfl (le_max_right _ _)))

theorem action_rows (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (k B η : ℝ) : Integrable (row q k B η f) (ν.prod ν) := by
  refine (power_integrable s p hf (memLp_const (1:ℝ)) k B η).congr
    (Eventually.of_forall fun w => ?_)
  rw [powerPair, mul_one]

theorem action_integrable (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (k B η : ℝ) : Integrable (action ν q k B η f) ν :=
  (action_rows s p hf k B η).integral_prod_left

theorem full_pair_integral (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν)
    (k B η : ℝ) : Integrable (fullPair q k B η f) (ν.prod ν) ∧
    (∫ w, fullPair q k B η f w ∂ν.prod ν) = form ν q k B η f := by
  have hy := Y_integrable s p hf
  have h₁ := hy.comp_fst ν
  have h₂ := hy.comp_snd ν
  have hi : Integrable (fun w => B * ((w.1 * f w.1 ^ 2 + w.2 * f w.2 ^ 2) / 2)) (ν.prod ν) :=
    ((h₁.add h₂).div_const 2).const_mul _
  have hp := pair_integrable s p hf k η
  refine ⟨hi.add hp, ?_⟩
  unfold fullPair form Y
  rw [integral_add hi hp, integral_const_mul, integral_div, integral_add h₁ h₂,
    integral_fun_fst (fun y => y * f y ^ 2), integral_fun_snd (fun y => y * f y ^ 2)]
  simp only [probReal_univ, one_smul]
  ring

private theorem graph_identity (q k B η : ℝ) (f g : ℝ → ℝ) {w : ℝ × ℝ}
    (ha : a w ≠ 0) (hr : r w ≠ 0) :
    fullPair q k B η (f+g) w - fullPair q k B η f w - fullPair q k B η g w =
      powerPair q k B η f g w + powerPair q k B η f g w.swap := by
  have he : a w.swap = a w := abs_sub_comm _ _
  have he' : r w.swap = r w := add_comm _ _
  simp only [fullPair, pair, dif, cross, gain, powerPair, row, weight, kernel, he, he',
    Prod.fst_swap, Prod.snd_swap, Pi.add_apply, G, ite_eq_right ha, ite_eq_right hr]
  ring

theorem weak_action (s : Scales q R ε) (p : Profile ε ν) (k B η : ℝ) (x y : Space ν) :
    weak ν q k B η x y = ∫ z, action ν q k B η x z * y z ∂ν := by
  have hx := Lp.memLp x
  have hy := Lp.memLp y
  have hi := power_integrable s p hx hy k B η
  have hi' : Integrable (fun w => powerPair q k B η x y w.swap) (ν.prod ν) := hi.swap
  obtain ⟨h₁,hx'⟩ := full_pair_integral s p hx k B η
  obtain ⟨h₂,hy'⟩ := full_pair_integral s p hy k B η
  obtain ⟨h₃,hxy'⟩ := full_pair_integral s p (hx.add hy) k B η
  have he : (∫ w, fullPair q k B η (⇑x+⇑y) w - fullPair q k B η x w -
      fullPair q k B η y w ∂ν.prod ν) =
      ∫ w, powerPair q k B η x y w + powerPair q k B η x y w.swap ∂ν.prod ν := by
    refine integral_congr_ae ?_
    filter_upwards [p.pairs,p.separated] with w hw hd
    exact graph_identity _ _ _ _ _ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hd))
      (zero_lt_one.trans_le (s.geom hw).2.2.1).ne'
  rw [integral_sub (h₃.sub' h₁) h₂, integral_sub h₃ h₁, hxy', hx', hy',
    integral_add hi hi', integral_prod_swap] at he
  dsimp only [weak, Hilbert.polar]
  rw [form_congr _ _ _ _ (Lp.coeFn_add x y), he, add_self_div_two, integral_prod _ hi]
  simp only [powerPair, action, integral_mul_const]

theorem action_of_weak (s : Scales q R ε) (p : Profile ε ν) {x y : Space ν} {c : ℝ}
    (h : ∀ z, weak ν q k B η x z = c * ⟪y,z⟫_ℝ) :
    action ν q k B η x =ᵐ[ν] (fun u => c * y u) := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (action_integrable s p (Lp.memLp x) k B η)
    (((Lp.memLp y).integrable (by norm_num)).const_mul c) ?_
  intro S hS hfin
  let z := indicatorConstLp 2 hS hfin.ne (1:ℝ)
  have he := h z
  rw [weak_action s p, real_inner_comm z y, L2.inner_indicatorConstLp_one hS hfin.ne] at he
  rw [integral_const_mul, ← he, ← integral_indicator hS]
  refine integral_congr_ae ?_
  have hz : ⇑z =ᵐ[ν] S.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  filter_upwards [hz] with u hu
  by_cases h' : u ∈ S <;> simp [hu,h']

theorem Mode.kernel_equations {x y : Space ν} {c : ℝ} (h : Mode ν q k B c x y)
    (s : Scales q R ε) (p : Profile ε ν) :
    (action ν q k B 0 y =ᵐ[ν] fun z => c * x z) ∧
    (action ν q k B 2 x =ᵐ[ν] fun z => -c * y z) :=
  ⟨action_of_weak s p h.1, action_of_weak s p h.2⟩

end GsqgSingular.Band
