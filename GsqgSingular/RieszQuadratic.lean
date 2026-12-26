/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BandRows

@[expose] public section

/-!
# Small symmetric corrections of the vertical energy

The form acts on the actual real L² strip. The bound uses only the
size of the two kernels on the support of the probability measure.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace
namespace GsqgSingular.Riesz
open Band (Space)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {V : ℝ → ℝ} {E : ℝ × ℝ → ℝ} {b : ℝ}

structure Small (ν : Measure ℝ) (V : ℝ → ℝ) (E : ℝ × ℝ → ℝ) (b : ℝ) : Prop where
  nonneg : 0 ≤ b
  diagonal : Measurable V
  kernel : Measurable E
  symmetric : ∀ w : ℝ × ℝ, E w.swap = E w
  diag_le : ∀ᵐ z ∂ν, ‖V z‖ ≤ b
  ker_le : ∀ᵐ w ∂ν.prod ν, ‖E w‖ ≤ b

def vPair (V : ℝ → ℝ) (x y : Space ν) (t : ℝ) := V t * (x t * y t)

def ePair (E : ℝ × ℝ → ℝ) (x y : Space ν) (w : ℝ × ℝ) := E w * (y w.1 * x w.2)

def extra (V : ℝ → ℝ) (E : ℝ × ℝ → ℝ) (x y : Space ν) :=
  (∫ t, vPair V x y t ∂ν) - ∫ w, ePair E x y w ∂ν.prod ν

omit [IsProbabilityMeasure ν] in
theorem Small.v_integrable (H : Small ν V E b) (x y : Space ν) :
    Integrable (vPair V x y) ν :=
  ((Lp.memLp x).integrable_mul (Lp.memLp y)).bdd_mul
    H.diagonal.aestronglyMeasurable H.diag_le

theorem Small.e_integrable (H : Small ν V E b) (x y : Space ν) :
    Integrable (ePair E x y) (ν.prod ν) :=
  (((Lp.memLp y).integrable (by norm_num)).mul_prod
    ((Lp.memLp x).integrable (by norm_num))).bdd_mul H.kernel.aestronglyMeasurable H.ker_le

theorem Small.extra_symm (H : Small ν V E b) (x y : Space ν) :
    extra V E x y = extra V E y x := by
  unfold extra
  congr 1
  · exact integral_congr_ae (Eventually.of_forall fun t => by rw [vPair,vPair,mul_comm (x t)])
  rw [← integral_prod_swap (ePair E x y)]
  exact integral_congr_ae (Eventually.of_forall fun w => by simp [ePair,H.symmetric,mul_comm])

theorem Small.extra_linear (H : Small ν V E b) (x y z : Space ν) (a : ℝ) :
    extra V E (x+a • y) z = extra V E x z + a * extra V E y z := by
  have hae : ⇑(x+a • y) =ᵐ[ν] fun t => x t + a*y t := by
    filter_upwards [Lp.coeFn_add x (a • y),Lp.coeFn_smul a y] with t ht hy
    simp only [ht,Pi.add_apply,Pi.smul_apply,hy,smul_eq_mul]
  have hv : vPair V (x+a • y) z =ᵐ[ν] fun t => vPair V x z t + a * vPair V y z t := by
    filter_upwards [hae] with t ht
    simp only [vPair,ht]
    ring
  have he : ePair E (x+a • y) z =ᵐ[ν.prod ν] fun w => ePair E x z w + a * ePair E y z w := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae_eq_comp hae] with w hw
    simp only [Function.comp_apply] at hw
    simp only [ePair,hw]
    ring
  unfold extra
  rw [integral_congr_ae hv,integral_congr_ae he,
    integral_add (H.v_integrable x z) ((H.v_integrable y z).const_mul _),
    integral_add (H.e_integrable x z) ((H.e_integrable y z).const_mul _),
    integral_const_mul,integral_const_mul]
  ring

theorem Small.extra_quad (H : Small ν V E b) (x y : Space ν) (a : ℝ) :
    extra V E (x+a • y) (x+a • y) =
      extra V E x x + 2*a*extra V E x y + a^2*extra V E y y := by
  rw [H.extra_linear,H.extra_symm x (x+a • y),H.extra_symm y (x+a • y),
    H.extra_linear,H.extra_linear,H.extra_symm y x]
  ring

theorem Small.extra_diag (H : Small ν V E b) (x : Space ν) :
    |extra V E x x| ≤ 2*b*‖x‖^2 := by
  have hv : |∫ t, vPair V x x t ∂ν| ≤ b*‖x‖^2 := by
    rw [← Real.norm_eq_abs,← Band.mass_space,Band.mass,← integral_const_mul]
    refine norm_integral_le_of_norm_le ((Lp.memLp x).integrable_sq.const_mul b) ?_
    filter_upwards [H.diag_le] with t ht
    rw [vPair,← sq,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)
  have he : |∫ w, ePair E x x w ∂ν.prod ν| ≤ b*‖x‖^2 := by
    rw [← Real.norm_eq_abs,← Band.mass_space,← Band.integral_av (Lp.memLp x),
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((Band.av_integrable (Lp.memLp x)).const_mul b) ?_
    filter_upwards [H.ker_le] with w hw
    rw [ePair,norm_mul,Real.norm_eq_abs (x w.1 * x w.2)]
    refine mul_le_mul hw ?_ (abs_nonneg _) H.nonneg
    rw [Band.av,abs_le]
    constructor <;> nlinarith [sq_nonneg (x w.1 - x w.2),sq_nonneg (x w.1 + x w.2)]
  unfold extra
  exact (abs_sub _ _).trans (by linarith only [hv,he])

theorem Small.extra_form (H : Small ν V E b) :
    ∃ A : Band.Hilbert.Bilin (Space ν), Band.Hilbert.Symm A ∧
      ∀ x y : Space ν, A x y = extra V E x y := by
  have hadd (x y : Space ν) :
      extra V E (x+y) (x+y) = extra V E x x + 2*extra V E x y + extra V E y y := by
    simpa using H.extra_quad x y 1
  have hp : Band.Hilbert.Poly (fun x : Space ν => extra V E x x) := by
    intro x y a
    dsimp only
    rw [H.extra_quad,hadd]
    ring
  obtain ⟨A,hA,ha⟩ := hp.represent H.extra_diag
  refine ⟨A,hA,fun x y => ?_⟩
  have h := ha (x+y)
  rw [hadd,map_add A x y,add_apply,map_add,map_add,hA y x,ha x,ha y] at h
  linarith only [h]

end GsqgSingular.Riesz
