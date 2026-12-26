/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothGain
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

/-!
# A Fourier moment starting at any order below minus one half

The two Fourier transforms in Mathlib use different domain types.
We identify the pointwise transform of an integrable L² function
with the L² transform using test functions, then apply Plancherel.
-/

noncomputable section
open Set MeasureTheory Filter Real SchwartzMap
open scoped FourierTransform ContDiff RealInnerProductSpace
namespace GsqgSingular.Band.Smooth

variable {r C : ℝ} {f g : ℝ → ℂ}

theorem exchange (hf : Integrable f) (hg : Integrable g) :
    (∫ z, g z * 𝓕 f z) = ∫ z, 𝓕 g z * f z := by
  let H := fun z u : ℝ => Riesz.wave (2*π*z) u * (f u * g z)
  have hi : Integrable (Function.uncurry H) (volume.prod volume) := by
    have h : Measurable (fun w : ℝ × ℝ => Riesz.wave (2*π*w.1) w.2) := by
      unfold Riesz.wave
      fun_prop
    refine ((hg.mul_prod hf).bdd_mul h.aestronglyMeasurable (c := 1)
      (Eventually.of_forall fun _ => (Riesz.wave_norm _ _).le)).congr ?_
    exact Eventually.of_forall fun w => by simp [H,Function.uncurry,mul_comm]
  have he (z : ℝ) : g z * 𝓕 f z = ∫ u, H z u := by
    rw [fourier_phase,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u => by dsimp only [H]; ring)
  simp_rw [he]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [fourier_phase,← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only [H]
  rw [show Riesz.wave (2*π*u) z = Riesz.wave (2*π*z) u by
    simp only [Riesz.wave]
    push_cast
    ring_nf]
  ring

theorem transform_eq_L2 (hf : Integrable f) (h₂ : MemLp f 2) :
    𝓕 f =ᵐ[volume] ⇑(𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) := by
  let u := h₂.toLp f
  let v : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 u
  apply ae_eq_of_integral_contDiff_smul_eq
    (continuous_fourier_of_integrable hf).locallyIntegrable
    ((Lp.memLp v).locallyIntegrable (by norm_num))
  intro g hg hgc
  have h₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let G := h₁.toSchwartzMap hd
  have he := congrArg (fun T : 𝓢'(ℝ, ℂ) => T G) (Lp.fourier_toTemperedDistribution_eq u)
  change 𝓕 (u : 𝓢'(ℝ, ℂ)) G = Lp.toTemperedDistribution v G at he
  rw [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at he
  change (∫ z, g z • 𝓕 f z) = ∫ z, g z • v z
  simp only [Complex.real_smul]
  change (∫ z, G z * 𝓕 f z) = ∫ z, G z * v z
  rw [exchange hf G.integrable]
  simp only [smul_eq_mul] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [h₂.coeFn_toLp] with z hz
  change 𝓕 (G : ℝ → ℂ) z * f z = 𝓕 (G : ℝ → ℂ) z * u z
  rw [show u z = f z from hz]

theorem W_continuous (r : ℝ) : Continuous (W r) := by
  unfold W
  exact (show Continuous (fun x : ℝ => 1+|x|) by fun_prop).rpow_const
    (fun x => Or.inl (by positivity))

theorem W_memLp (hr : r < -(1:ℝ)/2) : MemLp (W r) 2 := by
  refine (memLp_two_iff_integrable_sq (W_continuous r).aestronglyMeasurable).mpr ?_
  have hn : (Module.finrank ℝ ℝ : ℝ) < -(r+r) := by simp; linarith
  refine (integrable_one_add_norm (μ := (volume : Measure ℝ)) hn).congr
    (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [neg_neg,Real.norm_eq_abs,← show W (r+r) z = (1+|z|)^(r+r) from rfl,W_add,sq]

def startCost (r : ℝ) (hr : r < -(1:ℝ)/2) :=
  1 + ‖(W_memLp hr).toLp (W r)‖

theorem weighted_initial (hr : r < -(1:ℝ)/2) (hf : Integrable f) (h₂ : MemLp f 2) :
    Integrable (fun z => W r z * ‖𝓕 f z‖) ∧
    (∫ z, W r z * ‖𝓕 f z‖) ≤ ‖(W_memLp hr).toLp (W r)‖ * ‖h₂.toLp f‖ := by
  let v : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (h₂.toLp f)
  let w := (W_memLp hr).toLp (W r)
  let g := (Lp.memLp v).norm.toLp (fun z => ‖v z‖)
  have he : (fun z => W r z * ‖𝓕 f z‖) =ᵐ[volume] fun z => ⟪g z,w z⟫ := by
    filter_upwards [transform_eq_L2 hf h₂,(Lp.memLp v).norm.coeFn_toLp,
      (W_memLp hr).coeFn_toLp] with z hv hg hw
    rw [show g z = ‖v z‖ from hg,show w z = W r z from hw,show 𝓕 f z = v z from hv]
    rw [Real.inner_apply,mul_comm]
  have hn : ‖g‖ = ‖h₂.toLp f‖ := by
    rw [← Lp.norm_fourier_eq (h₂.toLp f)]
    change ‖(Lp.memLp v).norm.toLp (fun z => ‖v z‖)‖ = ‖v‖
    rw [Lp.norm_toLp,eLpNorm_norm _ (Lp.memLp v).aestronglyMeasurable,Lp.norm_def]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) g w).congr he.symm,?_⟩
  rw [integral_congr_ae he,← L2.inner_def,← hn,mul_comm]
  exact real_inner_le_norm _ _

end GsqgSingular.Band.Smooth
