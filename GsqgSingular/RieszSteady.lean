/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszSteadyLaw

@[expose] public section

/-!
# An exact steady state on the angular torus

The periodized velocity agrees with the velocity synthesized from the
actual multiplier of the equation. Smoothness of all velocity derivatives
then follows without differentiating the infinite image series.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff
namespace GsqgSingular.Riesz

variable {α ε δ L S R : ℝ} {φ : ℝ → ℝ}

theorem steady_even (φ : ℝ → ℝ) (α L δ : ℝ) :
    Function.Even (steadyScalar φ α L δ) := by
  intro z
  have h : background φ L (-z.2/δ) = background φ L (z.2/δ) := by
    rw [background,periodFold,periodFold,← (Equiv.neg ℤ).tsum_eq
      (fun j => Band.b φ (-z.2/δ+(j:ℝ)*L))]
    refine tsum_congr fun j => ?_
    simp only [Equiv.neg_apply,Int.cast_neg,neg_mul,neg_div,← neg_add]
    exact Band.b_even φ _
  simp only [steadyScalar,Prod.snd_neg,h]

theorem steady_mean (hL : 10 < L) (hδ : 0 < δ) (hper : δ*L = 2*π)
    (he : ε ≤ 1/10) (p : Band.Bump ε φ) : mean (steadyScalar φ α L δ) = 0 := by
  have hpos : 0 < L := by linarith
  have hi : Integrable (Band.b φ) := p.b_smooth.continuous.integrable_of_hasCompactSupport
    (p.b_compact he)
  let F := fun t => background φ L t - centralMean φ L
  have hz : (∫ t in segment L, F t) = 0 := by
    have hm : volume.real (segment L) = L := by
      rw [segment,Real.volume_real_Icc_of_le (by linarith)]
      ring
    have hc : IntegrableOn (fun _ : ℝ => centralMean φ L) (segment L) :=
      continuous_const.continuousOn.integrableOn_compact isCompact_Icc
    rw [show F = fun t => periodFold L (Band.b φ) t - centralMean φ L from rfl,
      integral_sub (periodFold_exists hpos hi).2 hc,periodFold_integral hpos hi,
      setIntegral_const,smul_eq_mul,hm,centralMean,mul_inv_cancel_left₀ hpos.ne',sub_self]
  have hw : (∫ t in segment L, wave (δ*(0:ℤ)) t * (F t:ℂ)) = 0 := by
    simp only [Int.cast_zero,mul_zero,wave,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,
      integral_complex_ofReal,hz]
  apply Complex.ofReal_injective
  rw [← FourierUnique.fourier_zero,show steadyScalar φ α L δ = δ^α • column δ F from rfl,
    Rescale.fourier_smul,show (0:Mode) = (0,0) from rfl,column_on_axis,integral_on_axis hδ hper,
    hw,smul_zero,smul_zero,mul_zero,Complex.ofReal_zero]

theorem steady_smooth (hL : 10 < L) (hδ : 0 < δ) (hper : δ*L = 2*π)
    (he : ε ≤ 1/10) (p : Band.Bump ε φ) : SmoothPeriodic (steadyScalar φ α L δ) := by
  have hs := column_smooth δ (background_smooth hL he p)
  have hp : Periodic (column δ (background φ L)) :=
    column_periodic hδ hper (periodFold_periodic _ _)
  exact ⟨contDiff_const.mul (hs.sub contDiff_const),
    fun x k => congrArg (fun a => δ^α * (a - centralMean φ L)) (hp x k)⟩

theorem steady_periodic (hδ : 0 < δ) (hper : δ*L = 2*π) (φ : ℝ → ℝ) (α : ℝ) :
    Periodic (steadyVelocity φ α L δ) := by
  have hp : Periodic (column δ (shear φ α L)) :=
    column_periodic hδ hper (periodFold_periodic _ _)
  exact fun x k => congrArg (fun a => (δ*a,(0:ℝ))) (hp x k)

theorem steady_eq (ha : 1 < α) (hu : α < 2) (hL : 10 < L)
    (hδ : 0 < δ) (hper : δ*L = 2*π) (he : ε ≤ 1/10) (p : Band.Bump ε φ) :
    steadyVelocity φ α L δ = Synthesis.velocity α (steadyScalar φ α L δ) := by
  have hs : SmoothPeriodic (steadyScalar φ α L δ) := steady_smooth hL hδ hper he p
  have hc : Continuous (column δ (shear φ α L)) :=
    column_continuous δ (periodicU_continuous ⟨by linarith,by linarith⟩ (by linarith) p hL)
  exact FourierUnique.velocity_unique ((continuous_const.mul hc).prodMk continuous_const)
    (Synthesis.velocity_smooth hu.le hs).continuous (steady_periodic hδ hper _ _)
    (Synthesis.velocity_periodic _ _) (steady_law ha hu hL hδ hper he p)
    (Synthesis.velocity_law hu.le hs)

theorem steady_transport (hL : 10 < L) (he : ε ≤ 1/10) (p : Band.Bump ε φ)
    (α δ : ℝ) (x : Point) :
    fderiv ℝ (steadyScalar φ α L δ) x (steadyVelocity φ α L δ x) = 0 := by
  let g := fun t => δ^α * (background φ L (t/δ) - centralMean φ L)
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul
    (((background_smooth hL he p).comp (contDiff_id.div_const δ)).sub contDiff_const)
  have hs : HasFDerivAt (@Prod.snd ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) x := hasFDerivAt_snd
  rw [show steadyScalar φ α L δ = g ∘ Prod.snd from rfl,
    fderiv_comp x (hg.differentiable (by simp) _) hs.differentiableAt,hs.fderiv,
    ContinuousLinearMap.comp_apply]
  exact map_zero _

theorem steady_solves (ha : 1 < α) (hu : α < 2) (hL : 10 < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (he : ε ≤ 1/10) (p : Band.Bump ε φ) (hS : 0 < S) :
    Solves α (steadyScalar φ α L δ) S (fun _ => steadyScalar φ α L δ)
      (fun _ => steadyVelocity φ α L δ) := by
  have hs : SmoothPeriodic (steadyScalar φ α L δ) := steady_smooth hL hδ hper he p
  have hv : ContDiff ℝ ∞ (steadyVelocity φ α L δ) := by
    rw [steady_eq ha hu hL hδ hper he p]
    exact Synthesis.velocity_smooth hu.le hs
  refine ⟨hS,rfl,(hs.1.comp contDiff_snd).contDiffOn,(hv.comp contDiff_snd).contDiffOn,
    fun _ _ => hs.2,fun _ _ => steady_periodic hδ hper _ _,
    fun _ _ => steady_law ha hu hL hδ hper he p,?_⟩
  intro t _ x
  rw [steady_transport hL he p,neg_zero]
  exact (hasDerivAt_const _ _).hasDerivWithinAt

end GsqgSingular.Riesz
