module

public import GsqgSingular.BandGraph

@[expose] public section

/-! # The real-parameter resolvent equation on both strips

The frequency k can be signed. The right hand side already contains
any Fourier derivative factor. The definition records the integrability
of the original kernel at almost every output height.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Filter
open Band (both graphRow graphAction)

abbrev FullGraph (ν : Measure ℝ) := Lp ℂ 2 (both ν)

def ResolventEquation (ν : Measure ℝ) (q k ζ : ℝ) (g f : ℝ → ℂ) : Prop :=
  ∀ᵐ z ∂both ν, Integrable (graphRow q k f z) (both ν) ∧
    (ζ:ℂ) * f z - graphAction ν q k 0 f z = g z

variable {ν : Measure ℝ} {q k ζ : ℝ} {g f g' f' : ℝ → ℂ}

theorem ResolventEquation.congr (h : ResolventEquation ν q k ζ g f)
    (hg : g' =ᵐ[both ν] g) (hf : f' =ᵐ[both ν] f) :
    ResolventEquation ν q k ζ g' f' := by
  filter_upwards [h,hg,hf] with z hz hg' hf'
  have hr : graphRow q k f' z =ᵐ[both ν] graphRow q k f z := by
    filter_upwards [hf] with w hw
    rw [graphRow,graphRow,hw]
  refine ⟨hz.1.congr hr.symm,?_⟩
  rw [hg',← hz.2,graphAction,graphAction,hf',integral_congr_ae hr]

theorem graphRow_neg_frequency (q k : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    graphRow q (-k) f t = graphRow q k f t := by
  funext z
  simp only [graphRow,Band.G,Band.L,Band.lossDensity,Band.damp,neg_sq]

theorem graphAction_neg_frequency (ν : Measure ℝ) (q k B : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    graphAction ν q (-k) B f t = -graphAction ν q k B f t := by
  simp only [graphAction,graphRow_neg_frequency,Complex.ofReal_neg,mul_neg,neg_mul]

theorem ResolventEquation.neg_frequency (h : ResolventEquation ν q k ζ g f) :
    ResolventEquation ν q (-k) (-ζ) (-g) f := by
  filter_upwards [h] with z hz
  rw [graphRow_neg_frequency,graphAction_neg_frequency,Complex.ofReal_neg,
    Pi.neg_apply,← hz.2]
  exact ⟨hz.1,by ring⟩

end GsqgSingular.Hyperplane
