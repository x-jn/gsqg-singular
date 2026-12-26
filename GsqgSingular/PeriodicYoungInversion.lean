/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PeriodicYoungScale
public import GsqgSingular.PeriodicYoungGrid
public import GsqgSingular.FourierUnique

@[expose] public section

/-!
# Inversion of the exterior series at every real point of the bands

No pointwise regularity of the original source is needed.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology
namespace GsqgSingular.PeriodicYoung

variable {α δ y : ℝ} {f : Field}

theorem raw_continuous (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hi : IntegrableOn f (source δ)) (hy : 1/2 ≤ |y|) (hy' : |y| ≤ 3/2)
    (hs : ∀ᵐ q ∂volume.restrict cell, f q ≠ 0 → |q.2| ≤ δ/8) :
    Continuous (fun x => raw α f (x,δ*y)) := by
  simp_rw [on_source hd hs]
  refine continuous_of_dominated
    (F:=fun x (q : Point) => f q * Riesz.periodicGreen α ((x,δ*y)-q))
    (μ:=volume.restrict (source δ)) ?_ ?_
    (hi.norm.mul_const (Riesz.complexConstant α * δ^(-α))) ?_
  · intro x
    exact hi.aestronglyMeasurable.mul
      (((Riesz.periodicGreen_measurable ha hb).comp (by fun_prop)).aestronglyMeasurable)
  · intro x
    filter_upwards [ae_restrict_mem (source_measurable _)] with q hq
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (real_bound ha hb hδ hd (source_vertical hq) hy hy' (x-q.1))
      (norm_nonneg _)
  · filter_upwards [ae_restrict_mem (source_measurable _)] with q hq
    have hv : |δ*y-q.2| ≤ π := by
      have h := abs_sub (δ*y) q.2
      rw [abs_mul,abs_of_pos hδ] at h
      linarith [mul_le_mul_of_nonneg_left hy' hδ.le,two_le_pi,source_vertical hq]
    have hn : δ*y-q.2 ≠ 0 := by
      intro he
      have hh := congrArg abs (sub_eq_zero.mp he)
      rw [abs_mul,abs_of_pos hδ] at hh
      linarith [mul_le_mul_of_nonneg_left hy hδ.le,source_vertical hq]
    refine continuous_const.mul (continuous_iff_continuousAt.mpr fun x => ?_)
    exact (green_off (z:=(x,δ*y)-q) ha hb hv hn).continuousAt.comp
      (f:=fun x => (x,δ*y)-q) (by fun_prop)

theorem raw_periodic (ha : 1 < α) (hb : α < 2) (f : Field) (y : ℝ) :
    Function.Periodic (fun x => raw α f (x,y)) (2*π) := by
  intro x
  simp only [raw]
  refine setIntegral_congr_fun measurableSet_Icc fun q _ => ?_
  rw [show (x+2*π,y)-q = ((x,y)-q)+lattice (1,0) by
    ext <;> simp [lattice]; ring,Riesz.periodicGreen_periodic ha hb]

theorem mode_summable (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hi : IntegrableOn f (source δ)) {Y : ℂ} (hy : Y ∈ domain) :
    Summable (fun j => mode α δ f j Y) := by
  refine Summable.of_norm_bounded
    ((reserve_sum (show 0 < 4*δ by positivity)).summable.mul_left
      (price α δ * size δ f)) ?_
  intro j
  simpa only [decay,reserve,show -(δ*|(j:ℝ)|)/8 = |(j:ℝ)| * (-(4*δ/32)) by ring] using
    mode_bound ha hb hδ hd hi j hy

theorem inverse_lift {g : ℝ → ℂ} {a : ℤ → ℂ} (hc : Continuous g)
    (hp : Function.Periodic g (2*π)) (hs : Summable a)
    (he : ∀ n : ℤ, a n = (2*π)⁻¹ • ∫ x in Icc (-π) π, Riesz.wave n x * g x)
    (x : ℝ) : HasSum (fun j => a j * Riesz.wave (-j) x) (g x) := by
  let : Fact (0 < 2*π) := ⟨two_pi_pos⟩
  let F : C(AddCircle (2*π), ℂ) := ⟨hp.lift,continuous_coinduced_dom.mpr hc⟩
  have hF (t : ℝ) : F (t : AddCircle (2*π)) = g t := rfl
  have hk : AddCircle.fourierCoeff F = a := by
    funext n
    rw [he,AddCircle.fourierCoeff_eq_intervalIntegral F n (-π),
      show -π+2*π = π by ring,intervalIntegral.integral_of_le (neg_le_self pi_pos.le),
      ← integral_Icc_eq_integral_Ioc]
    simp only [one_div,FourierUnique.character_eq,hF,smul_eq_mul,FourierUnique.character,Riesz.wave,
      Complex.ofReal_intCast]
  have hw (n : ℤ) : AddCircle.fourier n (x : AddCircle (2*π)) = Riesz.wave (-n) x := by
    simpa only [neg_neg,FourierUnique.character,Riesz.wave,Int.cast_neg,
      Complex.ofReal_neg,Complex.ofReal_intCast] using FourierUnique.character_eq (-n) x
  have hf := AddCircle.hasSum_fourier_series_apply_of_summable
    (show Summable (AddCircle.fourierCoeff F) from hk.symm ▸ hs) (x : AddCircle (2*π))
  simpa only [hk,hF,hw,smul_eq_mul,mul_comm] using hf

theorem inversion (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hi : IntegrableOn f (source δ)) (hy : 1/2 ≤ |y|) (hy' : |y| ≤ 3/2)
    (hs : ∀ᵐ q ∂volume.restrict cell, f q ≠ 0 → |q.2| ≤ δ/8) (x : ℝ) :
    HasSum (fun j => mode α δ f j y * Riesz.wave (-(δ*j)) x)
      (potential α δ f (x,y):ℂ) := by
  let g := fun t => (δ^2)⁻¹ • (raw α f (t,δ*y):ℂ)
  have hc : Continuous g := (continuous_const (y:=((δ^2)⁻¹:ℝ))).smul
    (Complex.continuous_ofReal.comp (raw_continuous ha hb hδ hd hi hy hy' hs))
  have hp : Function.Periodic g (2*π) := fun t =>
    congrArg (fun z : ℝ => (δ^2)⁻¹ • (z:ℂ)) (raw_periodic ha hb f (δ*y) t)
  have he (n : ℤ) : mode α δ f n y =
      (2*π)⁻¹ • ∫ t in Icc (-π) π, Riesz.wave n t * g t := by
    rw [mode_eq ha hb hδ hd hi hy hy' n hs]
    simp only [g,mul_smul_comm,integral_smul,smul_comm ((2*π)⁻¹:ℝ) ((δ^2)⁻¹:ℝ)]
  have hh := inverse_lift hc hp
    (mode_summable ha hb hδ hd hi (target_subset (target_real hy hy'))) he (δ*x)
  have hw (n : ℤ) : Riesz.wave (-n) (δ*x) = Riesz.wave (-(δ*n)) x := by
    rw [Riesz.wave,Riesz.wave]
    congr 1
    push_cast
    ring
  simp only [hw] at hh
  convert hh using 1
  simp [potential,g,Complex.real_smul]

end GsqgSingular.PeriodicYoung
