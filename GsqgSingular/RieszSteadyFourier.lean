/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszSteadyProfile
public import GsqgSingular.PeriodicYoungScale
public import GsqgSingular.Rescale

@[expose] public section

/-!
# The angular Fourier law for a rescaled vertical profile
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff
namespace GsqgSingular.Riesz

variable {α q ε δ L y : ℝ} {φ f g : ℝ → ℝ}

def column (δ : ℝ) (f : ℝ → ℝ) : Field := fun z => f (z.2/δ)

theorem column_periodic (hδ : 0 < δ) (hper : δ*L = 2*π) (hp : Function.Periodic f L) :
    Periodic (column δ f) := by
  intro x j
  have he : (x+lattice j).2/δ = x.2/δ + j.2 • L := by
    simp only [Prod.snd_add,lattice,zsmul_eq_mul,← hper]
    field_simp
  unfold column
  rw [he]
  exact hp.zsmul j.2 (x.2/δ)

theorem column_smooth (δ : ℝ) (hc : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (column δ f) :=
  hc.comp (contDiff_snd.div_const δ)

theorem column_continuous (δ : ℝ) (hc : Continuous f) : Continuous (column δ f) :=
  hc.comp (continuous_snd.div_const δ)

def characterIntegral (F : ℝ → ℝ) (n : ℤ) :=
  ∫ x in Icc (-π) π, (F x:ℂ) * FourierUnique.character n x

theorem column_fourier (δ : ℝ) (f : ℝ → ℝ) (k : Mode) :
    fourier (column δ f) k = ((2*π)^2)⁻¹ •
      ((∫ x in Icc (-π) π, FourierUnique.character k.1 x) *
        characterIntegral (fun y => f (y/δ)) k.2) := by
  rw [fourier,cell,Icc_prod_eq,Measure.volume_eq_prod,characterIntegral,
    ← setIntegral_prod_mul (FourierUnique.character k.1)
      (fun y => (f (y/δ):ℂ) * FourierUnique.character k.2 y)]
  congr 1
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) ?_
  rintro ⟨x,y⟩ _
  simp only [column,FourierUnique.character]
  rw [← mul_assoc,mul_comm _ ((f (y/δ)):ℂ),mul_assoc,← Complex.exp_add]
  push_cast
  ring_nf

theorem column_off_axis (δ : ℝ) (f : ℝ → ℝ) {k : Mode} (hk : k.1 ≠ 0) :
    fourier (column δ f) k = 0 := by
  rw [column_fourier,show (∫ x in Icc (-π) π, FourierUnique.character k.1 x) = 0 from
    Shift.integral_phase_coord hk,zero_mul,smul_zero]

theorem column_on_axis (δ : ℝ) (f : ℝ → ℝ) (n : ℤ) :
    fourier (column δ f) (0,n) = (2*π)⁻¹ • characterIntegral (fun y => f (y/δ)) n := by
  have h : (∫ x in Icc (-π) π, FourierUnique.character 0 x) = ((2*π:ℝ):ℂ) := by
    simp only [FourierUnique.character,Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,
      setIntegral_const,Real.volume_real_Icc_of_le (neg_le_self pi_pos.le),
      Complex.real_smul,mul_one]
    congr 1
    ring
  simp only [column_fourier,h,Complex.real_smul]
  have hp : ((2*π:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr two_pi_pos.ne'
  rw [Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_inv]
  field_simp

theorem integral_on_axis (hδ : 0 < δ) (hper : δ*L = 2*π) (f : ℝ → ℝ) (n : ℤ) :
    characterIntegral (fun y => f (y/δ)) n =
      δ • ∫ t in segment L, wave (δ*n) t * (f t:ℂ) := by
  let F := fun y => (f (y/δ):ℂ) * FourierUnique.character n y
  have h := Measure.setIntegral_comp_smul_of_pos volume F (segment L) hδ
  rw [PeriodicYoung.horizontal_cell hδ hper,Module.finrank_self,pow_one] at h
  have he (t : ℝ) : F (δ • t) = wave (δ*n) t * (f t:ℂ) := by
    rw [smul_eq_mul]
    simp only [F,mul_div_cancel_left₀ _ hδ.ne',FourierUnique.character,wave]
    push_cast
    ring_nf
  simpa only [characterIntegral,he,smul_inv_smul₀ hδ.ne'] using
    (congrArg (δ • ·) h).symm

theorem multiplier_scale (hδ : 0 < δ) (α : ℝ) (n : ℤ) :
    multiplier (α-1) 0 (δ*n) = δ^(α-2) * symbol α (0,n) := by
  rw [← multiplier_mode]
  by_cases hn : n = 0
  · simp [multiplier,hn]
  have hn' : (n:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  simp only [multiplier,Int.cast_zero,true_and,ite_eq_right hn',
    ite_eq_right (mul_ne_zero hδ.ne' hn'),mul_pow,zero_pow (by decide : 2 ≠ 0),zero_add]
  rw [mul_rpow (sq_nonneg _) (sq_nonneg _),← rpow_natCast_mul hδ.le,
    show (2:ℕ)*(-((1-(α-1))/2):ℝ) = α-2 by push_cast; ring]

end GsqgSingular.Riesz
