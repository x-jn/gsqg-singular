/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszEverywhere
public import GsqgSingular.FirstProfileModes
public import GsqgSingular.GraphKernelEigen

@[expose] public section

/-!
# Exact angular potential of a single horizontal wave

The periodic block acts on an arbitrary smooth, vertically periodic
complex density. Diagonal and seam sections are removed as countable
sets in the vertical integral before evaluating any horizontal integral.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace GsqgSingular.Riesz
open GraphKernel (phase)
open GraphLevel (periodicKernel periodInterval periodCell cellIntegrand cellPotential physical)

variable {α δ L k y : ℝ} {F : ℝ → ℂ} {n : ℤ}

def planarWave (k : ℝ) (F : ℝ → ℂ) : Field := fun z => (phase (k*z.1) * F z.2).re

def profileMode (α L k : ℝ) (F : ℝ → ℂ) (Y : ℝ) :=
  ∫ y in segment L, (periodicBlock (α-1) L k (Y-y):ℂ) * F y

def angularWave (α δ : ℝ) (n : ℤ) (F : ℝ → ℂ) :=
  physical (δ^α) δ (planarWave (δ*n) F)

theorem horizontal_smooth (k : ℝ) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (planarWave k F) :=
  Complex.reCLM.contDiff.comp ((Synthesis.character_smooth.comp
    (contDiff_const.mul contDiff_fst)).mul (hF.comp contDiff_snd))

theorem horizontal_x (hper : δ*L = 2*π) (n : ℤ) (F : ℝ → ℂ) (y : ℝ) :
    Function.Periodic (fun x => planarWave (δ*n) F (x,y)) L := by
  have he (x : ℝ) : phase (δ*n*x) = wave (δ*n) (-x) := by
    simpa using FirstProfile.phase_wave (δ*n) (-x)
  intro x
  have hh : wave (δ*n) (-(x+L)) = wave (δ*n) (-x) := by
    simpa only [Int.cast_neg,Int.cast_one,neg_mul,one_mul,← neg_add] using
      wave_period hper n (-1) (-x)
  simp only [planarWave,he,hh]

theorem horizontal_y (hF : Function.Periodic F L) (k x : ℝ) :
    Function.Periodic (fun y => planarWave k F (x,y)) L :=
  fun y => congrArg (fun w => (phase (k*x) * w).re) (hF y)

theorem angular_smooth (hδ : 0 < δ) (hper : δ * L = 2*π)
    (hp : Function.Periodic F L) (hF : ContDiff ℝ ∞ F) (α : ℝ) (n : ℤ) :
    SmoothPeriodic (angularWave α δ n F) :=
  ⟨contDiff_const.mul ((horizontal_smooth _ hF).comp (contDiff_id.const_smul δ⁻¹)),
    GraphLevel.physical_periodic _ hδ hper (horizontal_x hper n F) (horizontal_y hp _)⟩

theorem angular_eq (hδ : 0 < δ) (α : ℝ) (n : ℤ) (F : ℝ → ℂ) (z : Point) :
    angularWave α δ n F z = δ^α * (phase (n*z.1) * F (z.2/δ)).re := by
  simp only [angularWave,physical,planarWave,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    inv_mul_eq_div,show δ*(n:ℝ)*(z.1/δ) = n*z.1 by field_simp]

theorem profileMode_integrable (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hk : k ≠ 0)
    (hF : Continuous F) (Y : ℝ) :
    IntegrableOn (fun y => (periodicBlock (α-1) L k (Y-y):ℂ) * F y) (segment L) := by
  let b := periodicBlock (α-1) L k
  have hp : Function.Periodic b L := periodFold_periodic _ _
  have ht : -(L/2) ≤ L/2 := by linarith
  have hi : IntervalIntegrable b volume (-(L/2)) (-(L/2)+L) := by
    rw [show -(L/2)+L = L/2 by ring,intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact periodicBlock_integrable ⟨by linarith,by linarith⟩ hL hk
  have hh := (hp.intervalIntegrable hL.ne' hi (Y- -(L/2)) (Y-L/2)).comp_sub_left Y
  rw [sub_sub_cancel,sub_sub_cancel,intervalIntegrable_iff_integrableOn_Icc_of_le ht] at hh
  exact hh.ofReal.mul_continuousOn hF.continuousOn isCompact_Icc

theorem shifted_row (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hδ : 0 < δ)
    (hper : δ * L = 2*π) (hn : n ≠ 0) (Y : ℝ) :
    ∀ᵐ y : ℝ, ∀ b : ℂ,
      (∫ r in periodInterval L, periodicKernel α δ r (Y-y) *
        (phase (δ*n*(-r)) * b).re) =
      ((periodicBlock (α-1) L (δ*n) (Y-y):ℂ) * b).re := by
  have he : ∀ᵐ y : ℝ, ∀ i : ℤ, Y-y-i • L ≠ 0 ∧ Y-y-i • L ≠ L/2 := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [volume.ae_ne (Y-i • L),volume.ae_ne (Y-i • L-L/2)] with y h₁ h₂
    exact ⟨fun h => h₁ (by linarith),fun h => h₂ (by linarith)⟩
  filter_upwards [he] with y hy b
  obtain ⟨i,hi,_⟩ := existsUnique_sub_zsmul_mem_Ioc hL (Y-y) (-(L/2))
  have hv : |Y-y-i • L| < L/2 := abs_lt.mpr
    ⟨hi.1,lt_of_le_of_ne (hi.2.trans_eq (by ring)) (hy i).2⟩
  have hw : |δ*(Y-y-i • L)| < π := by
    rw [abs_mul,abs_of_pos hδ]
    exact (mul_lt_mul_of_pos_left hv hδ).trans_eq (by rw [← mul_div_assoc,hper]; ring)
  have h₁ (r : ℝ) : Function.Periodic (periodicKernel α δ r) L :=
    (GraphLevel.torus_kernel ha hu).scaled_vertical _ hper r
  have h₂ : Function.Periodic (periodicBlock (α-1) L (δ*n)) L := periodFold_periodic _ _
  have hh := FirstProfile.mode_real ha hu hδ hper hw (hy i).1 (δ*n) b 1
  rw [periodicMode_eq_periodicBlock ha hu hδ hL hper hn hv.le (hy i).1] at hh
  simpa only [one_mul,Function.Periodic.sub_zsmul_eq h₂,
    show ∀ r, periodicKernel α δ r (Y-y-i • L) = periodicKernel α δ r (Y-y) from
      fun r => (h₁ r).sub_zsmul_eq i] using hh

theorem wave_potential (ha : 1 < α) (hu : α < 2) (hL : 0 < L) (hδ : 0 < δ)
    (hper : δ * L = 2*π) (hn : n ≠ 0)
    (hp : Function.Periodic F L) (hF : ContDiff ℝ ∞ F) (z : Point) :
    Synthesis.potential α (angularWave α δ n F) z =
      δ^2 * (phase (n*z.1) * profileMode α L (δ*n) F (z.2/δ)).re := by
  let w := planarWave (δ*n) F
  let q : Point := δ⁻¹ • z
  let J := cellIntegrand (periodicKernel α δ) w q
  have hG := GraphLevel.torus_kernel ha hu
  have hc : Continuous w := (horizontal_smooth _ hF).continuous
  have hi : IntegrableOn J (periodCell L) := by
    have hm : IsCompact (periodCell L) := isCompact_Icc.prod isCompact_Icc
    have ht : Continuous (GraphLevel.verticalReflection q.2) :=
      continuous_fst.prodMk (continuous_const.sub continuous_snd)
    have h₁ := (hG.scaled_locally (δ^α) hδ).integrableOn_isCompact (hm.image ht)
    have h₂ := ((GraphLevel.verticalReflection_preserves q.2).integrableOn_image
      (GraphLevel.verticalReflection q.2).measurableEmbedding).mp h₁
    have h₃ : Continuous (fun v : Point => w (q.1-v.1,v.2)) :=
      hc.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
    exact h₂.mul_continuousOn h₃.continuousOn hm
  have hh : Integrable J ((volume.restrict (periodInterval L)).prod
      (volume.restrict (periodInterval L))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hi
  have hj := profileMode_integrable ha hu hL
    (mul_ne_zero hδ.ne' (Int.cast_ne_zero.mpr hn)) hF.continuous (z.2/δ)
  have hv := hG.physical_potential (w:=w) (a:=δ^α) hδ hL hper (horizontal_y hp _) hc
    (angular_smooth hδ hper hp hF α n) z hi
  have hr : (phase (n*z.1) * profileMode α L (δ*n) F (z.2/δ)).re =
      ∫ y in segment L, (phase (n*z.1) *
        ((periodicBlock (α-1) L (δ*n) (z.2/δ-y):ℂ) * F y)).re := by
    rw [profileMode,← integral_const_mul]
    exact (integral_re (hj.const_mul (phase (n*z.1)))).symm
  rw [angularWave,hv,hr]
  congr 1
  change (∫ p in periodCell L, J p) = _
  rw [periodCell,Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm _ hh]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (shifted_row ha hu hL hδ hper hn (z.2/δ))] with y hy
  have he (r : ℝ) : J (r,y) = periodicKernel α δ r (z.2/δ-y) *
      (phase (δ*n*(-r)) * (phase (n*z.1) * F y)).re := by
    have hx : phase (δ*n*(q.1-r)) = phase (δ*n*(-r)) * phase (n*z.1) := by
      rw [phase,phase,phase,← Complex.exp_add]
      congr 1
      rw [show q.1 = z.1/δ from inv_mul_eq_div _ _,show δ*(n:ℝ)*(z.1/δ-r) =
        δ*n*(-r) + n*z.1 by field_simp; ring]
      push_cast
      ring
    simp only [J,cellIntegrand,w,planarWave,hx,show q.2 = z.2/δ from inv_mul_eq_div _ _]
    rw [mul_assoc]
  change (∫ r in periodInterval L, J (r,y)) = _
  simp_rw [he]
  rw [hy,mul_left_comm]

end GsqgSingular.Riesz
