/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandEulerian
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Strong scalar evolution on the vertical line

Time differentiation is simultaneous in unweighted complex L² and
pointwise off a common null set. The leading coefficient is k times
the phase growth parameter. All times here belong to the frozen model.
-/

noncomputable section
open Set MeasureTheory Filter Real
namespace GsqgSingular.Band

variable {q k B a : ℝ} {b : ℝ → ℝ} {g : ℝ → ℂ}

def scalarFlow (k a : ℝ) (g : ℝ → ℂ) (t z : ℝ) : ℂ := exp (k*a*t) • g z

def ScalarEvolution (q k B : ℝ) (b : ℝ → ℝ) (u : ℝ → ℝ → ℂ) : Prop :=
  (∀ t, Integrable (u t) ∧ MemLp (u t) 2) ∧
  (∀ᵐ z, ∀ t, Integrable (scalarRow q k b (u t) z) ∧
    HasDerivAt (fun t => u t z) (scalarAction q k B b (u t) z) t) ∧
  ∃ H : ℝ → Lp ℂ 2 (volume : Measure ℝ),
    (∀ t, ⇑(H t) =ᵐ[volume] u t) ∧
    (∀ t, ∃ V : Lp ℂ 2 (volume : Measure ℝ), HasDerivAt H V t ∧
      ⇑V =ᵐ[volume] scalarAction q k B b (u t)) ∧
    Tendsto (fun t => ‖H t‖) atTop atTop

theorem scalarFlow_row (q k a : ℝ) (b : ℝ → ℝ) (g : ℝ → ℂ) (t z : ℝ) :
    scalarRow q k b (scalarFlow k a g t) z =
    fun w => exp (k*a*t) • scalarRow q k b g z w := by
  funext w
  simp only [scalarRow,scalarFlow,Complex.real_smul]
  ring

theorem scalarFlow_action (q k B a : ℝ) (b : ℝ → ℝ) (g : ℝ → ℂ) (t z : ℝ) :
    scalarAction q k B b (scalarFlow k a g t) z =
    exp (k*a*t) • scalarAction q k B b g z := by
  rw [scalarAction,scalarFlow_row,integral_smul,scalarAction]
  simp only [scalarFlow,Complex.real_smul]
  ring

theorem ScalarMode.evolves (hm : ScalarMode q k B a b g) (hk : 0 < k) (ha : 0 < a) :
    ScalarEvolution q k B b (scalarFlow k a g) := by
  obtain ⟨hi,hg,hn,he⟩ := hm
  let u := hg.toLp g
  have hu : ⇑u =ᵐ[volume] g := hg.coeFn_toLp
  have hne : u ≠ 0 := by
    intro hz
    apply hn
    rw [hz] at hu
    exact hu.symm.trans (Lp.coeFn_zero ℂ 2 volume)
  let H := fun t : ℝ => exp (k*a*t) • u
  refine ⟨fun t => ⟨hi.smul (exp (k*a*t)),hg.const_smul (exp (k*a*t))⟩,?_,H,?_,?_,?_⟩
  · filter_upwards [he] with z hz
    intro t
    rw [scalarFlow_row,scalarFlow_action,hz.2]
    refine ⟨hz.1.smul (exp (k*a*t)),?_⟩
    have hd : HasDerivAt (fun t => scalarFlow k a g t z) ((exp (k*a*t) * (k*a)) • g z) t := by
      simpa only [scalarFlow,mul_one] using! (((hasDerivAt_id' t).const_mul (k*a)).exp.smul_const (g z))
    rw [mul_smul] at hd
    simpa only [Complex.real_smul] using hd
  · intro t
    filter_upwards [Lp.coeFn_smul (exp (k*a*t)) u,hu] with z hz he'
    rw [show H t = exp (k*a*t) • u from rfl,hz,Pi.smul_apply,he']
    rfl
  · intro t
    refine ⟨(exp (k*a*t) * (k*a)) • u,?_,?_⟩
    · simpa only [H,mul_one] using! (((hasDerivAt_id' t).const_mul (k*a)).exp.smul_const u)
    filter_upwards [Lp.coeFn_smul (exp (k*a*t) * (k*a)) u,hu,he] with z hz he' hs
    rw [hz,Pi.smul_apply,he',scalarFlow_action,hs.2,mul_smul]
    simp only [Complex.real_smul]
  · have hn' (t : ℝ) : ‖H t‖ = exp (k*a*t) * ‖u‖ := by
      rw [show H t = exp (k*a*t) • u from rfl,norm_smul,norm_of_nonneg (exp_pos _).le]
    simp_rw [hn']
    exact (tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (mul_pos hk ha))).atTop_mul_const (norm_pos_iff.mpr hne)

end GsqgSingular.Band
