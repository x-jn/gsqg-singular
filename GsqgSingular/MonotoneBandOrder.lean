/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandKernelAction
public import Mathlib.MeasureTheory.Function.LpOrder

@[expose] public section

/-!
# An order principle for the odd block on L²

Add a multiple of the mean to the odd block. Up to the gap, this
preserves the sign of the off-diagonal kernel. At points of contact
the ordering of two inputs reverses for their images. This implies
a comparison principle without selecting pointwise extrema.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {q R ε k B j : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {x y z : Space ν}

def liftK (s : Scales q R ε) (p : Profile ε ν) (k B j : ℝ) : Space ν →L[ℝ] Space ν :=
  formOp s p k B 0 + j • (innerSL ℝ (e ν)).smulRight (e ν)

theorem liftK_apply (s : Scales q R ε) (p : Profile ε ν) (k B j : ℝ) (x : Space ν) :
    liftK s p k B j x = formOp s p k B 0 x + (j * ⟪e ν,x⟫_ℝ) • e ν := by
  rw [mul_smul]
  rfl

theorem liftK_zero (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ) :
    liftK s p k B 0 = formOp s p k B 0 := by simp [liftK]

theorem liftK_coercive (s : Scales q R ε) (p : Profile ε ν) (hk : k ∈ Icc 0 R)
    (hB : 0 ≤ B) (hj : j ≤ gap q R) (x : Space ν) :
    (j + Klo q R k B) * ‖x‖ ^ 2 ≤ ⟪x,liftK s p k B j x⟫_ℝ := by
  have h := K_gap s p (Lp.memLp x) hk hB
  have hm := mul_le_mul_of_nonneg_right hj (variance_nonneg (Lp.memLp x))
  rw [variance,mass_space,mean_space] at h hm
  rw [liftK_apply,inner_add_right,formOp_self,real_inner_smul_right,real_inner_comm (e ν) x]
  unfold K at h
  linarith only [h,hm]

theorem formOp_ae (s : Scales q R ε) (p : Profile ε ν) (k B η : ℝ) (x : Space ν) :
    (formOp s p k B η x : ℝ → ℝ) =ᵐ[ν] action ν q k B η x := by
  have h (y : Space ν) :
      weak ν q k B η x y = 1 * ⟪formOp s p k B η x,y⟫_ℝ := by rw [one_mul,formOp_inner]
  simpa using (action_of_weak s p h).symm

def liftedRow (q k B j : ℝ) (x : ℝ → ℝ) (w : ℝ × ℝ) :=
  row q k B 0 x w + j * x w.2

theorem liftK_rows (s : Scales q R ε) (p : Profile ε ν) (k B j : ℝ) (x : Space ν) :
    ∀ᵐ u ∂ν, Integrable (fun v => liftedRow q k B j x (u,v)) ν ∧
      liftK s p k B j x u = ∫ v, liftedRow q k B j x (u,v) ∂ν := by
  have hi := ((Lp.memLp x).integrable (by norm_num)).const_mul j
  rw [liftK_apply,← mean_space]
  filter_upwards [(action_rows s p (Lp.memLp x) k B 0).prod_right_ae,
    Lp.coeFn_add (formOp s p k B 0 x) ((j * mean ν x) • e ν),
    Lp.coeFn_smul (j * mean ν x) (e ν),e_ae ν,formOp_ae s p k B 0 x] with u hu h₁ h₂ he hx
  refine ⟨hu.add hi,?_⟩
  rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,he,hx,smul_eq_mul,mul_one]
  unfold liftedRow
  rw [integral_add hu hi,integral_const_mul]
  rfl

theorem liftK_contact (s : Scales q R ε) (p : Profile ε ν) (hk : k ∈ Icc 0 R)
    (B : ℝ) (hj : j ≤ gap q R) (hxy : x ≤ y) :
    ∀ᵐ u ∂ν, x u = y u → liftK s p k B j y u ≤ liftK s p k B j x u := by
  filter_upwards [p.strip,liftK_rows s p k B j x,liftK_rows s p k B j y] with u hu hx hy
  intro he
  rw [hx.2,hy.2]
  refine integral_mono_ae hy.1 hx.1 ?_
  have hn : ∀ᵐ v ∂ν, u ≠ v := by
    rw [ae_iff]
    simpa [eq_comm] using p.null_singleton u
  filter_upwards [p.strip,hn,(Lp.coeFn_le x y).mpr hxy] with v hv hne hle
  obtain ⟨ha,_,hr,_⟩ := s.geom (w := (u,v)) ⟨hu,hv⟩
  have hc : j ≤ kernel q k 0 (u,v) := by
    have hp : 0 < a (u,v) := abs_pos.mpr (sub_ne_zero.mpr hne)
    simpa [kernel,sub_eq_add_neg] using hj.trans (s.close hk hp ha hr)
  simp only [liftedRow,row,he]
  linarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hle)]

theorem liftK_sup_le (s : Scales q R ε) (p : Profile ε ν) (hk : k ∈ Icc 0 R)
    (hj : j ≤ gap q R) (hx : liftK s p k B j x ≤ z) (hy : liftK s p k B j y ≤ z) :
    liftK s p k B j (x ⊔ y) ≤ z := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [liftK_contact s p hk B hj (le_sup_left (a := x) (b := y)),
    liftK_contact s p hk B hj (le_sup_right (a := x) (b := y)),
    Lp.coeFn_sup x y,(Lp.coeFn_le _ _).mpr hx,(Lp.coeFn_le _ _).mpr hy] with u h₁ h₂ h h₃ h₄
  rw [h,Pi.sup_apply] at h₁ h₂
  rcases le_total (x u) (y u) with hl|hl
  · exact (h₂ (sup_eq_right.mpr hl).symm).trans h₄
  exact (h₁ (sup_eq_left.mpr hl).symm).trans h₃

omit [IsProbabilityMeasure ν] in
theorem inner_mono_space (hx : 0 ≤ x) (h : y ≤ z) : ⟪x,y⟫_ℝ ≤ ⟪x,z⟫_ℝ := by
  rw [← sub_nonneg,← inner_sub_right,L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [(Lp.coeFn_nonneg _).mpr hx,(Lp.coeFn_nonneg _).mpr (sub_nonneg.mpr h)]
    with u hu hv
  rw [Real.inner_apply]
  exact mul_nonneg hu hv

theorem liftK_norm_le (s : Scales q R ε) (p : Profile ε ν) (hk : k ∈ Icc 0 R)
    (hB : 0 ≤ B) (hj : j ≤ gap q R) (hx : 0 ≤ x) (hz : liftK s p k B j x ≤ z) :
    (j + Klo q R k B) * ‖x‖ ≤ ‖z‖ := by
  rcases (norm_nonneg x).eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact norm_nonneg _
  have hu := (liftK_coercive s p hk hB hj x).trans
    ((inner_mono_space hx hz).trans (real_inner_le_norm x z))
  apply le_of_mul_le_mul_right _ h
  simpa only [mul_assoc,← sq,mul_comm ‖z‖] using hu

theorem liftK_compare (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hr : k ≤ R) (hB : 0 ≤ B) (hj : j ∈ Icc 0 (gap q R))
    (hxy : liftK s p k B j x ≤ liftK s p k B j y) : x ≤ y := by
  have h₁ : liftK s p k B j (x-y) ≤ 0 := by rw [map_sub]; exact sub_nonpos.mpr hxy
  have h₂ := liftK_sup_le s p ⟨hk.le,hr⟩ hj.2 h₁ (show liftK s p k B j 0 ≤ 0 from
    (map_zero _).le)
  have h₃ := liftK_norm_le s p ⟨hk.le,hr⟩ hB hj.2 le_sup_right h₂
  rw [norm_zero] at h₃
  have hpos := add_pos_of_nonneg_of_pos hj.1 (Klo_pos s hk hB)
  have h₄ := norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h₃ hpos)
  exact sub_nonpos.mp (le_trans le_sup_left h₄.le)

def excess (x : Space ν) (c : ℝ) := (|x| - c • e ν) ⊔ 0

theorem excess_ae (x : Space ν) (c : ℝ) :
    ⇑(excess x c) =ᵐ[ν] fun u => max (|x u| - c) 0 := by
  unfold excess
  filter_upwards [Lp.coeFn_sup (|x| - c • e ν) 0,Lp.coeFn_sub |x| (c • e ν),
    Lp.coeFn_abs x,Lp.coeFn_smul c (e ν),e_ae ν,Lp.coeFn_zero ℝ 2 ν]
    with u h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁,Pi.sup_apply,h₂,Pi.sub_apply,h₃,h₄,Pi.smul_apply,h₅,smul_eq_mul,mul_one,h₆]
  rfl

theorem excess_bound {c : ℝ} (hx : ‖excess x c‖ = 0) :
    ∀ᵐ u ∂ν, |x u| ≤ c := by
  have he := norm_eq_zero.mp hx
  have h := excess_ae x c
  rw [he] at h
  filter_upwards [h,Lp.coeFn_zero ℝ 2 ν] with u hu hz
  have h₁ : max (|x u|-c) 0 = 0 := hu.symm.trans hz
  exact sub_nonpos.mp ((le_max_left _ _).trans h₁.le)

theorem liftK_excess_le (s : Scales q R ε) (p : Profile ε ν)
    (hk : k ∈ Icc 0 R) (hj : j ≤ gap q R) {c : ℝ} (hz : 0 ≤ z)
    (hx : |liftK s p k B j x| ≤ c • liftK s p k B j (e ν) + z) :
    liftK s p k B j (excess x c) ≤ z := by
  refine liftK_sup_le s p hk hj ?_ (by rwa [map_zero])
  rw [map_sub,map_smul,sub_le_iff_le_add']
  change liftK s p k B j (x ⊔ -x) ≤ _
  apply liftK_sup_le s p hk hj
  · exact (le_abs_self _).trans hx
  rw [map_neg]
  exact (neg_le_abs _).trans hx

end GsqgSingular.Band
