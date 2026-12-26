/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierRigidity
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

/-!
# Identification of the amplitude coefficients by actual derivatives

The exact uncut graph potential is evaluated at the finite polynomial
before taking derivatives in the amplitude.
-/

noncomputable section
namespace GsqgSingular.Carrier
open Horizontal.VerticalJet
open scoped Topology

def nonlinearChange (α ε ω : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff)
    (x y r : ℝ) : ℝ :=
  potentialChange α ω φ p Z r x y - displacement p (line α ε ω φ Z) r (x,y)

variable {α ε ω μ y : ℝ} {φ : ℝ → ℝ} {p : ℕ} {Z : Coeff} {f : ℝ → ℂ}

theorem graph_taylor (H : Region α ε ω φ) (hp : 1 ≤ p)
    (hZ : ∀ j k, Regular ε (Z j k)) (hz : ∀ j, Z j 0 = 0)
    (hre : ∀ r x y, (displacement p Z r (x,y) : ℂ) = polynomial p Z r x y)
    (x : ℝ) (hy : y ∈ domain ε) :
    HasFPowerSeriesAt (nonlinearChange α ε ω φ p Z x y)
      (FormalMultilinearSeries.ofScalars ℝ
        (fun j => (synth (form α ε ω φ p Z) j x y).re)) 0 := by
  obtain ⟨δ,hδ,h⟩ := local_series H hp hZ hz hre
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with r hr
  have hr' : |r| ≤ δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hr
    exact hr.le
  have hs := Complex.reCLM.hasSum (h r hr' x y hy).1
  simpa only [correction,nonlinearChange,displacement,FormalMultilinearSeries.coeff_ofScalars,
    Complex.reCLM_apply,Complex.sub_re,Complex.ofReal_re,zero_add,
    ← Complex.ofReal_pow,Complex.re_ofReal_mul,smul_eq_mul] using hs


theorem Solution.potential_coefficient (s : Solution α ε ω μ φ f p Z)
    (H : Region α ε ω φ) (R : Resolves α ε ω μ φ)
    (hf : Band.SmoothWave ε φ (α-1) ω μ f) (hp : 1 ≤ p)
    (x : ℝ) (hy : y ∈ domain ε) (j : ℕ) :
    synth (form α ε ω φ p Z) j x y =
      ((iteratedDeriv j (nonlinearChange α ε ω φ p Z x y) 0 / j.factorial : ℝ) : ℂ) := by
  have ht := graph_taylor H hp s.regular (s.mean H R) (s.real H R hf) x hy
  have ha : AnalyticAt ℝ (nonlinearChange α ε ω φ p Z x y) 0 := ⟨_,ht⟩
  have he := ht.eq_formalMultilinearSeries (AnalyticAt.hasFPowerSeriesAt ha)
  have hc := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ => q.coeff j) he
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hc
  rw [←hc]
  exact (real_of_conj (synth_conj (H.form_conj (fun i _ => s.regular i)
    (fun i _ => (s.symmetry H R hf i).1)) x y)).symm

end GsqgSingular.Carrier
