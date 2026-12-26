/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszLinearSign
public import GsqgSingular.RieszReplica

@[expose] public section

/-!
# Vertical convolution on ordinary complex L²

For each horizontal frequency, row and column masses of the periodic
kernel agree exactly. This permits an L² estimate without any local
square-integrability assumption on the kernel.
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Riesz

abbrev ringMeasure (L : ℝ) : Measure ℝ := volume.restrict (segment L)
abbrev RingSpace (L : ℝ) := Lp ℂ 2 (ringMeasure L)

variable {α L k M : ℝ} {μ : Measure ℝ} {f : ℝ → ℂ} {b : ℝ → ℝ}

theorem ring_square (μ : Measure ℝ) (f : Lp ℂ 2 μ) :
    (∫ x, ‖f x‖^2 ∂μ) = ‖f‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem schur_row (hb : ∀ y, 0 ≤ b y) (hi : Integrable b μ)
    (hM : 0 < M) (he : (∫ y, b y ∂μ) = M)
    (h₁ : Integrable (fun y => (b y:ℂ) * f y) μ)
    (h₂ : Integrable (fun y => b y * ‖f y‖^2) μ) :
    ‖∫ y, (b y:ℂ)*f y ∂μ‖^2 ≤ M * ∫ y, b y * ‖f y‖^2 ∂μ := by
  let t := ‖∫ y, (b y:ℂ)*f y ∂μ‖
  have ht : 0 ≤ t := norm_nonneg _
  have h₃ : Integrable (fun y => b y * ‖f y‖) μ := h₁.norm.congr
    (Eventually.of_forall fun y => by dsimp only; rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hb y)])
  have hh : t ≤ ∫ y, b y * ‖f y‖ ∂μ :=
    norm_integral_le_of_norm_le h₃ (Eventually.of_forall fun y => by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hb y)])
  have hw := integral_mono ((h₃.const_mul (2*M*t)))
    ((h₂.const_mul (M^2)).add (hi.const_mul (t^2))) (fun y => by
      simp only [Pi.add_apply]
      linarith only [mul_nonneg (hb y) (sq_nonneg (M*‖f y‖-t))])
  rw [integral_const_mul,integral_add' (h₂.const_mul (M^2)) (hi.const_mul (t^2)),
    integral_const_mul,integral_const_mul,he] at hw
  change t^2 ≤ _
  apply le_of_mul_le_mul_left _ hM
  linarith only [hw,mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*M*t by positivity)]

theorem schur_column (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hk : 0 < k) (z : ℝ) :
    Integrable (fun x => periodicBlock (α-1) L k (x-z)) (ringMeasure L) ∧
    (∫ x in segment L, periodicBlock (α-1) L k (x-z)) = k^(α-2) := by
  let b := periodicBlock (α-1) L k
  have he : (fun x => b (x-z)) = (fun x => b (z-x)) := by
    funext x
    unfold b
    rw [show x-z = -(z-x) by ring,periodicBlock_even]
  change Integrable (fun x => b (x-z)) (ringMeasure L) ∧
    (∫ x in segment L, b (x-z)) = _
  rw [he]
  have hp : Function.Periodic b L := periodFold_periodic _ _
  refine ⟨?_,(GraphLevel.integral_flip hL hp z).trans (periodicBlock_mass ha hu hL hk)⟩
  have ht : -(L/2) ≤ L/2 := by linarith
  have hi : IntervalIntegrable b volume (-(L/2)) (-(L/2)+L) := by
    rw [show -(L/2)+L = L/2 by ring,intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact periodicBlock_integrable ⟨by linarith,by linarith⟩ hL hk.ne'
  have hh := (hp.intervalIntegrable hL.ne' hi (z- -(L/2)) (z-L/2)).comp_sub_left z
  rw [sub_sub_cancel,sub_sub_cancel,intervalIntegrable_iff_integrableOn_Icc_of_le ht] at hh
  exact hh

theorem schur_fubini (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hk : 0 < k)
    {g : ℝ → ℝ} (hg : Integrable g (ringMeasure L)) :
    Integrable (fun w : ℝ × ℝ => periodicBlock (α-1) L k (w.1-w.2) * g w.2)
      ((ringMeasure L).prod (ringMeasure L)) := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hm := (periodicBlock_measurable hq L k).comp
    (measurable_fst.sub measurable_snd : Measurable (fun w : ℝ × ℝ => w.1-w.2))
  have hem : AEStronglyMeasurable
      (fun w : ℝ × ℝ => periodicBlock (α-1) L k (w.1-w.2) * g w.2)
      ((ringMeasure L).prod (ringMeasure L)) :=
    hm.aestronglyMeasurable.mul hg.1.comp_snd
  refine (integrable_prod_iff' hem).mpr
    ⟨Eventually.of_forall fun z => (schur_column ha hu hL hk z).1.mul_const (g z),?_⟩
  refine (hg.norm.const_mul (k^(α-2))).congr (Eventually.of_forall fun z => ?_)
  simp only [norm_mul]
  simp_rw [Real.norm_of_nonneg (periodicBlock_nonneg hq L k _)]
  rw [integral_mul_const]
  exact congrArg (· * ‖g z‖) (schur_column ha hu hL hk z).2.symm

theorem schur_integrable (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hk : 0 < k)
    (hf : MemLp f 2 (ringMeasure L)) :
    Integrable (fun w : ℝ × ℝ => (periodicBlock (α-1) L k (w.1-w.2):ℂ) * f w.2)
      ((ringMeasure L).prod (ringMeasure L)) := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hm := Complex.continuous_ofReal.measurable.comp ((periodicBlock_measurable hq L k).comp
    (measurable_fst.sub measurable_snd : Measurable (fun w : ℝ × ℝ => w.1-w.2)))
  have hi := schur_fubini ha hu hL hk (hf.integrable (by norm_num)).norm
  refine hi.mono' ?_ (Eventually.of_forall fun w => ?_)
  · exact hm.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (periodicBlock_nonneg hq _ _ _)]

theorem profileMode_L2 (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hk : 0 < k)
    (hf : MemLp f 2 (ringMeasure L)) :
    MemLp (profileMode α L k f) 2 (ringMeasure L) ∧
      (∫ x in segment L, ‖profileMode α L k f x‖^2) ≤
        (k^(α-2))^2 * ∫ y in segment L, ‖f y‖^2 := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  let b := periodicBlock (α-1) L k
  let M := k^(α-2)
  let g (x : ℝ) := M * ∫ y in segment L, b (x-y) * ‖f y‖^2
  have hb := schur_integrable ha hu hL hk hf
  have hi := schur_fubini ha hu hL hk ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
  have hg : Integrable g (ringMeasure L) := hi.integral_prod_left.const_mul M
  have h : ∀ᵐ x ∂ringMeasure L, ‖profileMode α L k f x‖^2 ≤ g x := by
    filter_upwards [hb.prod_right_ae,hi.prod_right_ae] with x hx hx'
    have hc : (fun y => b (x-y)) = fun y => b (y-x) := by
      funext y
      unfold b
      rw [show x-y = -(y-x) by ring,periodicBlock_even]
    refine schur_row (b:=fun y => b (x-y)) (fun _ => periodicBlock_nonneg hq _ _ _)
      ?_ (rpow_pos_of_pos hk _) ?_ hx hx'
    · rw [hc]
      exact (schur_column ha hu hL hk x).1
    rw [hc]
    exact (schur_column ha hu hL hk x).2
  have hm : AEStronglyMeasurable (profileMode α L k f) (ringMeasure L) := hb.integral_prod_left.1
  have hj : Integrable (fun x => ‖profileMode α L k f x‖^2) (ringMeasure L) :=
    hg.mono' (show AEStronglyMeasurable (fun x => ‖profileMode α L k f x‖^2) _ by
      simp only [sq]; exact hm.norm.mul hm.norm) (h.mono fun _ hh => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hh)
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr hj,(integral_mono_ae hj hg h).trans_eq ?_⟩
  have hs : (∫ x, ∫ y, b (x-y)*‖f y‖^2 ∂ringMeasure L ∂ringMeasure L) =
      ∫ y, ∫ x, b (x-y)*‖f y‖^2 ∂ringMeasure L ∂ringMeasure L := integral_integral_swap hi
  unfold g
  rw [integral_const_mul,hs]
  have he (y : ℝ) : (∫ x, b (x-y)*‖f y‖^2 ∂ringMeasure L) = M * ‖f y‖^2 := by
    rw [integral_mul_const]
    exact congrArg (· * ‖f y‖^2) (schur_column ha hu hL hk y).2
  simp_rw [he]
  rw [integral_const_mul,← mul_assoc,← sq]

end GsqgSingular.Riesz
