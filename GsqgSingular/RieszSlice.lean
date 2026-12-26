/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszLinearized
public import GsqgSingular.PeriodicYoungReal

@[expose] public section

/-!
# Horizontal projections of arbitrary smooth angular fields

The transform in the angular variable is unnormalized. Only the
vertical argument is measured in the coordinates of period L.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped ContDiff ComplexConjugate
namespace GsqgSingular.Riesz
open FourierUnique (character continuous_character)

variable {δ L α : ℝ} {f g : Field}

def slice (δ : ℝ) (f : Field) (n : ℤ) (y : ℝ) :=
  ∫ x in Icc (-π) π, (f (x,δ*y):ℂ) * character n x

theorem slice_integrable (hf : Continuous f) (δ : ℝ) (n : ℤ) (y : ℝ) :
    IntegrableOn (fun x => (f (x,δ*y):ℂ) * character n x) (Icc (-π) π) :=
  ((Complex.continuous_ofReal.comp (hf.comp
    (continuous_id.prodMk continuous_const))).mul (continuous_character n)).continuousOn
      |>.integrableOn_compact isCompact_Icc

theorem slice_continuous (hf : Continuous f) (δ : ℝ) (n : ℤ) : Continuous (slice δ f n) := by
  apply continuous_parametric_integral_of_continuous
    (f := fun y x => (f (x,δ*y):ℂ) * character n x) _ isCompact_Icc
  exact (Complex.continuous_ofReal.comp (hf.comp
    (continuous_snd.prodMk (continuous_const.mul continuous_fst)))).mul
      ((continuous_character n).comp continuous_snd)

theorem slice_periodic (hp : Periodic f) (hper : δ*L = 2*π) (n : ℤ) :
    Function.Periodic (slice δ f n) L := by
  intro y
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  have h : f (x,δ*(y+L)) = f (x,δ*y) := by
    simpa [lattice,Prod.mk_add_mk,mul_add,hper] using hp (x,δ*y) (0,1)
  simp only [h]

theorem periodic_line (hp : Periodic f) (y : ℝ) :
    Function.Periodic (fun x => f (x,y)) (2*π) := by
  intro x
  simpa [lattice,Prod.mk_add_mk] using hp (x,y) (1,0)

theorem slice_neg (δ : ℝ) (f : Field) (n : ℤ) (y : ℝ) :
    slice δ f (-n) y = conj (slice δ f n y) := by
  rw [slice,slice,← integral_conj]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  simp only [map_mul,Complex.conj_ofReal,character,← Complex.exp_conj,Int.cast_neg,
    map_neg,Complex.conj_I,map_intCast]
  ring_nf

theorem slice_injective (hf : Continuous f) (hp : Periodic f) (hδ : 0 < δ)
    (hz : slice δ f 0 = 0) (h : ∀ j : ℕ, slice δ f ((j+1:ℕ):ℤ) = 0) : f = 0 := by
  have he (n : ℤ) (hn : 0 < n) : slice δ f n = 0 := by
    exact (show ((n.toNat-1+1:ℕ):ℤ) = n by omega) ▸ h (n.toNat-1)
  have ht (n : ℤ) (y : ℝ) : slice δ f n y = 0 := by
    rcases lt_trichotomy n 0 with hn|rfl|hn
    · rw [← neg_neg n,slice_neg,he _ (neg_pos.mpr hn),Pi.zero_apply,map_zero]
    · exact congrFun hz _
    exact congrFun (he n hn) _
  funext z
  apply Complex.ofReal_injective
  rw [Pi.zero_apply,Complex.ofReal_zero]
  refine FourierUnique.unique_one (f:=fun x => (f (x,z.2):ℂ))
    (Complex.continuous_ofReal.comp (hf.comp (continuous_id.prodMk continuous_const)))
    (fun x => congrArg Complex.ofReal (periodic_line hp z.2 x)) ?_ z.1
  intro n
  have h₁ := ht n (z.2/δ)
  rw [slice,mul_div_cancel₀ _ hδ.ne'] at h₁
  exact (setIntegral_congr_fun measurableSet_Icc (fun x _ => mul_comm _ _)).trans h₁

theorem slice_add (δ : ℝ) (hf : Continuous f) (hg : Continuous g) (n : ℤ) (y : ℝ) :
    slice δ (f+g) n y = slice δ f n y + slice δ g n y := by
  simp only [slice,Pi.add_apply,Complex.ofReal_add,add_mul]
  exact integral_add (slice_integrable hf δ n y) (slice_integrable hg δ n y)

theorem slice_smul (δ a : ℝ) (f : Field) (n : ℤ) (y : ℝ) :
    slice δ (a • f) n y = (a:ℂ) * slice δ f n y := by
  simp only [slice,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc,integral_const_mul]

theorem slice_derivative (hf : SmoothPeriodic f) (δ : ℝ) (n : ℤ) (y : ℝ) :
    slice δ (fun z => fderiv ℝ f z (1,0)) n y = Complex.I*n*slice δ f n y := by
  apply FourierDeriv.integral_deriv
    ((FourierDeriv.derivative_continuous (hf.1.of_le (by simp)) (1,0)).comp
      (continuous_id.prodMk continuous_const)) _ (periodic_line hf.2 _) n
  intro x
  exact ((hf.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ _)))

theorem slice_translate (hp : Periodic f) (δ : ℝ) (n : ℤ) (y s : ℝ) :
    (∫ x in Icc (-π) π, (f (x-s,δ*y):ℂ) * character n x) =
    wave n s * slice δ f n y := by
  let F (x : ℝ) := (f (x,δ*y):ℂ) * character n x
  have he (x : ℝ) : character n x = wave n x := by
    simp only [character,wave,Complex.ofReal_intCast]
  have hF : Function.Periodic F (2*π) := by
    intro x
    have hh : wave n (x+2*π) = wave n x := by
      simpa using wave_period (δ:=1) (L:=2*π) (one_mul _) n 1 x
    have h₁ : f (x+2*π,δ*y) = f (x,δ*y) := periodic_line hp _ _
    simp only [F,h₁,he,hh]
  change _ = wave n s * ∫ x in Icc (-π) π, F x
  rw [← PeriodicYoung.integral_translate hF s,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  simp only [F,he]
  rw [wave_sub n x s,mul_left_comm]

end GsqgSingular.Riesz
