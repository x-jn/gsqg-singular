/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandScalarTime
public import GsqgSingular.RieszShear
public import Mathlib.Analysis.Convolution

@[expose] public section

/-!
# Fourier multiplier identification on the vertical line

The perturbation potential has multiplier (k²+η²)^((α-2)/2) for k > 0.
The background shear comes from the same symbol at horizontal frequency
zero applied to minus the derivative of the scalar. The zero frequency
convention applies to the latter after cancellation.
-/

noncomputable section
open Set MeasureTheory Filter
namespace GsqgSingular.Band

variable {ε q R k B a : ℝ} {φ : ℝ → ℝ} {f g : ℝ → ℂ}

def potential (q k : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ z, g z * (Riesz.block q k (t-z) : ℂ)

def transform (f : ℝ → ℂ) (η : ℝ) := ∫ z, Riesz.wave η z * f z

theorem transform_integrable (hg : Integrable g) (η : ℝ) :
    Integrable (fun z => Riesz.wave η z * g z) := by
  have hm : Measurable (Riesz.wave η) := by unfold Riesz.wave; fun_prop
  exact hg.bdd_mul hm.aestronglyMeasurable (c := 1)
    (Eventually.of_forall fun z => (Riesz.wave_norm η z).le)

theorem potential_integrable (hq : q ∈ Ioo (0:ℝ) 1) (hk : 0 < k) (hg : Integrable g) :
    Integrable (potential q k g) ∧
      ∀ᵐ t, Integrable (fun z => g z * (Riesz.block q k (t-z) : ℂ)) := by
  have hi : Integrable (fun z => (Riesz.block q k z : ℂ)) :=
    (Riesz.block_integrable hq hk.ne').ofReal
  have hr := hg.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hi
  exact ⟨hr.integral_prod_left,hr.prod_right_ae⟩

theorem potential_transform (hq : q ∈ Ioo (0:ℝ) 1) (hk : 0 < k) (hg : Integrable g) (η : ℝ) :
    transform (potential q k g) η = transform g η * (Riesz.multiplier q k η : ℂ) := by
  let F := fun z => Riesz.wave η z * g z
  let K := fun z => Riesz.wave η z * (Riesz.block q k z : ℂ)
  let L := ContinuousLinearMap.mul ℝ ℂ
  have hi : Integrable F := transform_integrable hg η
  have hj : Integrable K := Riesz.block_transform_integrable hq hk.ne' η
  have he : (fun t => Riesz.wave η t * potential q k g t) = convolution F K L volume := by
    funext t
    rw [convolution_def,potential,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change Riesz.wave η t * (g z * (Riesz.block q k (t-z) : ℂ)) = F z * K (t-z)
    rw [Riesz.wave_sub η t z]
    unfold F K
    ring
  rw [transform,he,integral_convolution L hi hj]
  change transform g η * (∫ z, K z) = _
  rw [show (∫ z, K z) = _ from Riesz.block_transform hq hk.ne' η]

theorem Bump.graph_potential (h : Bump ε φ) (hε : ε ≤ 1/10)
    (q : ℝ) (hk : 0 < k) (f : ℝ → ℂ) (t : ℝ) :
    (∫ z, graphRow q k f t z ∂both (density φ)) = potential q k (scalarWave φ f) t := by
  rw [h.graph_integral hε,potential]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [h.scalarWave_eq hε,Riesz.block,abs_of_pos hk]
  simp only [graphRow,Complex.real_smul]
  ring

/-- An equation in the vertical coordinate with the two multiplier identities.
Here U is real, ψ is the perturbation potential and g is the scalar wave. -/
def SymbolMode (q k B a : ℝ) (b U : ℝ → ℝ) (g ψ : ℝ → ℂ) : Prop :=
  Integrable g ∧ MemLp g 2 ∧ ¬ (g =ᵐ[volume] 0) ∧ Integrable ψ ∧
  Integrable U ∧ Integrable (fun z => -deriv b z) ∧
  (∀ η, transform ψ η = transform g η * (Riesz.multiplier q k η : ℂ)) ∧
  (∀ η, transform (fun z => (U z : ℂ)) η =
    transform (fun z => ((-deriv b z : ℝ) : ℂ)) η * (Riesz.multiplier q 0 η : ℂ)) ∧
  ∀ᵐ z, -Complex.I * (k : ℂ) * ((U z + B*z : ℝ) • g z +
      deriv b z • ψ z) = ((k*a : ℝ) : ℂ) * g z

theorem GraphMode.symbol (hm : GraphMode (density φ) q k B a f) (s : Scales q R ε)
    (h : Bump ε φ) (hk : 0 < k) : SymbolMode q k B a (b φ) (U (density φ) q)
      (scalarWave φ f) (potential q k (scalarWave φ f)) := by
  have hp := h.probability
  have hg := h.scalarWave_integrable s.thin hm.1
  refine ⟨hg,h.scalarWave_memLp s.thin hm.1,h.scalarWave_ne_zero s.thin hm.2.1,
    (potential_integrable s.exponent hk hg).1,Riesz.U_integrable s.exponent h.profile,?_,
    potential_transform s.exponent hk hg,Riesz.U_bump_transform s.exponent h,?_⟩
  · refine (h.integrable.sub h.integrable.comp_neg).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply,(h.b_deriv z).deriv,neg_sub]
  filter_upwards [(h.graph_ae s.thin).mp hm.2.2] with z hz
  by_cases hw : evenBump φ z = 0
  · simp [scalarWave,(h.b_sign s.thin z).deriv,hw]
  have he := (hz hw).2
  rw [graphAction,h.graph_potential s.thin q hk] at he
  simp only [scalarWave,Complex.real_smul]
  push_cast at he ⊢
  linear_combination -((deriv (b φ) z : ℝ) : ℂ) * he

end GsqgSingular.Band
