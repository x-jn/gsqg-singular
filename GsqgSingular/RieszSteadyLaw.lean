/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszSteadyFourier

@[expose] public section

/-!
# Angular velocity of the exact steady scalar
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology ContDiff
namespace GsqgSingular.Riesz

variable {α q ε δ L t : ℝ} {φ f g : ℝ → ℝ}

def background (φ : ℝ → ℝ) (L : ℝ) := periodFold L (Band.b φ)
def densityDerivative (φ : ℝ → ℝ) (L : ℝ) :=
  periodFold L (fun z => -deriv (Band.b φ) z)
def shear (φ : ℝ → ℝ) (α L : ℝ) := periodicU (Band.density φ) (α-1) L
def centralMean (φ : ℝ → ℝ) (L : ℝ) := L⁻¹ * ∫ t, Band.b φ t
def steadyScalar (φ : ℝ → ℝ) (α L δ : ℝ) : Field :=
  fun z => δ^α * (background φ L (z.2/δ) - centralMean φ L)
def steadyVelocity (φ : ℝ → ℝ) (α L δ : ℝ) (z : Point) : Point :=
  (δ * shear φ α L (z.2/δ),0)

theorem b_supported (he : ε ≤ 1/10) (p : Band.Bump ε φ) (z : ℝ) (hz : 5/4 ≤ |z|) :
    Band.b φ z = 0 := p.outer_zero he (by linarith)

theorem b'_supported (he : ε ≤ 1/10) (p : Band.Bump ε φ) (z : ℝ) (hz : 5/4 ≤ |z|) :
    -deriv (Band.b φ) z = 0 := by
  have h : Band.b φ =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually
      (lt_mem_nhds (show 1+ε < |z| by linarith))] with x hx
    exact p.outer_zero he hx.le
  rw [h.deriv_eq,deriv_const',neg_zero]

theorem background_smooth (hL : 10 < L) (he : ε ≤ 1/10) (p : Band.Bump ε φ) :
    ContDiff ℝ ∞ (background φ L) := fold_smooth hL (b_supported he p) p.b_smooth

theorem densityDerivative_smooth (hL : 10 < L) (he : ε ≤ 1/10) (p : Band.Bump ε φ) :
    ContDiff ℝ ∞ (densityDerivative φ L) :=
  fold_smooth hL (b'_supported he p) (contDiff_infty_iff_deriv.mp p.b_smooth).2.neg

theorem background_deriv (hL : 10 < L) (he : ε ≤ 1/10) (p : Band.Bump ε φ) (t : ℝ) :
    HasDerivAt (background φ L) (-(densityDerivative φ L t)) t :=
  fold_deriv hL (b_supported he p) (b'_supported he p) (fun z => by
    rw [neg_neg]; exact (p.b_deriv z).differentiableAt.hasDerivAt) t

theorem scaled_period (hδ : 0 < δ) (hper : δ * L = 2*π) (hp : Function.Periodic f L) :
    Function.Periodic (fun y => f (y/δ)) (2*π) := by
  intro y
  dsimp only
  rw [show (y+2*π)/δ = y/δ + L by rw [← hper]; field_simp]
  exact hp _

theorem scaled_density (hL : 10 < L) (hδ : 0 < δ) (hper : δ*L = 2*π)
    (he : ε ≤ 1/10) (p : Band.Bump ε φ) (n : ℤ) :
    characterIntegral (fun y => densityDerivative φ L (y/δ)) n =
      -(δ:ℂ) * Complex.I * n * characterIntegral (fun y => background φ L (y/δ)) n := by
  let g := fun y => -(densityDerivative φ L (y/δ)) * (1/δ)
  have hd (x : ℝ) : HasDerivAt (fun t => background φ L (t/δ)) (g x) x :=
    (background_deriv hL he p _).comp x ((hasDerivAt_id' x).div_const δ)
  have hg : Continuous g :=
    ((densityDerivative_smooth hL he p).continuous.comp
      (continuous_id.div_const δ)).neg.mul continuous_const
  have h := FourierDeriv.integral_deriv hg hd
    (scaled_period hδ hper (periodFold_periodic _ _)) n
  rw [characterIntegral,characterIntegral,mul_assoc (-(δ:ℂ)) Complex.I,mul_assoc,
    ← h,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  simp only [g,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one]
  field_simp

theorem shear_transform (ha : 1 < α) (hu : α < 2) (hL : 10 < L)
    (hδ : 0 < δ) (hper : δ*L = 2*π) (he : ε ≤ 1/10) (p : Band.Bump ε φ) (n : ℤ) :
    (δ:ℂ) * characterIntegral (fun y => shear φ α L (y/δ)) n =
      -(n:ℂ) * Complex.I * symbol α (0,n) * ((δ^α:ℝ):ℂ) *
        characterIntegral (fun y => background φ L (y/δ)) n := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hshift : characterIntegral (fun y => shear φ α L (y/δ)) n =
      characterIntegral (fun y => densityDerivative φ L (y/δ)) n *
      (multiplier (α-1) 0 (δ*n):ℂ) := by
    rw [integral_on_axis hδ hper,integral_on_axis hδ hper,shear,densityDerivative,
      periodicU_bump_transform hq (by linarith) hper p,smul_mul_assoc]
  have heq : δ^α = δ^(α-2)*δ^2 := by rw [rpow_sub hδ,rpow_two,div_mul_cancel₀ _ (by positivity)]
  rw [hshift,multiplier_scale hδ,scaled_density hL hδ hper he p,heq,Complex.ofReal_mul,
    Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem steady_law (ha : 1 < α) (hu : α < 2) (hL : 10 < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (he : ε ≤ 1/10) (p : Band.Bump ε φ) :
    VelocityLaw α (steadyScalar φ α L δ) (steadyVelocity φ α L δ) := by
  have hs : steadyScalar φ α L δ = fun x =>
      (δ^α • column δ (background φ L)) x - δ^α*centralMean φ L := by
    funext x
    rw [steadyScalar,mul_sub]
    rfl
  rw [hs]
  apply Shift.velocity_sub_const (f:=(δ^α:ℝ) • column δ (background φ L))
    (continuous_const.smul (column_continuous δ (background_smooth hL he p).continuous))
  intro k
  change fourier (δ • column δ (shear φ α L)) k = _ ∧ fourier (fun _ => 0) k = _
  rw [Rescale.fourier_smul,Rescale.fourier_smul,show fourier (fun _ => 0) k = 0 by simp [fourier]]
  by_cases hk : k.1 = 0
  · obtain ⟨m,n⟩ := k
    change m = 0 at hk
    subst m
    rw [column_on_axis,column_on_axis,Complex.real_smul,Complex.real_smul,
      mul_left_comm (δ:ℂ),shear_transform ha hu hL hδ hper he p]
    simp only [Int.cast_zero,zero_mul,and_true]
    ring
  rw [column_off_axis _ _ hk,column_off_axis _ _ hk]
  simp only [mul_zero,and_self]

end GsqgSingular.Riesz
