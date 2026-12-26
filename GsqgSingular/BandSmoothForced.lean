/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothBootstrap
public import GsqgSingular.BandSmoothForcedEquation
public import GsqgSingular.BandSmoothMass
public import GsqgSingular.HyperplaneResolventBasic

@[expose] public section

/-!
# Uniform vertical regularity of the forced graph resolvent

A bound on the graph L² solution and an order-m vertical jet of the
forcing give an order-m jet of the solution. The same argument works
for both signs of the horizontal wave number. No spectral separation
is assumed in this estimate.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace
namespace GsqgSingular.Band
open Horizontal Horizontal.VerticalJet Hyperplane

variable {ε q R : ℝ} {φ : ℝ → ℝ} {ν : Measure ℝ}

theorem graph_mass [IsProbabilityMeasure ν] (f : FullGraph ν) :
    (∫ z, ‖f z‖ ∂both ν) ≤ 2 * ‖f‖ := by
  have hfin : IsFiniteMeasure (both ν) := by unfold both; infer_instance
  have hmass : (both ν).real univ = 2 := by
    rw [measureReal_def,both,add_apply,measure_univ,measure_univ,
      ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  rcases (norm_nonneg f).eq_or_lt with hf|hf
  · have he := norm_eq_zero.mp hf.symm
    subst f
    have h₀ : (fun z => ‖(0 : FullGraph ν) z‖) =ᵐ[both ν] fun _ => (0:ℝ) := by
      filter_upwards [Lp.coeFn_zero ℂ 2 (both ν)] with z hz
      exact (congrArg (fun w : ℂ => ‖w‖) hz).trans norm_zero
    rw [integral_congr_ae h₀,integral_zero,norm_zero,mul_zero]
  have hi := ((Lp.memLp f).integrable (by norm_num)).norm
  have hj := (Lp.memLp f).norm.integrable_sq
  have hk := integrable_const (μ := both ν) (‖f‖^2)
  have hsq : (∫ z, ‖f z‖ ^ 2 ∂both ν) = ‖f‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have hle := integral_mono (hi.const_mul (2*‖f‖)) (hk.add hj)
    (fun z => by
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖f‖ - ‖f z‖)])
  rw [integral_const_mul,integral_add' hk hj,hsq,integral_const,hmass,smul_eq_mul] at hle
  apply le_of_mul_le_mul_left _ hf
  nlinarith [sq_nonneg ‖f‖]

theorem forced_regular (s : Scales q R ε) (h : Bump ε φ) (m : ℕ) :
    ∃ C > 0, ∀ k ζ : ℝ, k ≠ 0 → 0 ≤ ζ →
      ∀ (f : FullGraph (density φ)) (g : ℝ → ℂ) (M : ℝ), JetBound ε g m M →
      ResolventEquation (density φ) q k ζ g f →
        ∃ v : Jet (domain ε) m, value 0 v =ᵐ[both (density φ)] f ∧
          ‖v‖ ≤ C * (‖f‖ + M/(ζ+|k|)) := by
  have hp := h.probability
  obtain ⟨C,hC,hc⟩ := Smooth.regular_fixed s h m
  refine ⟨C,hC,?_⟩
  intro k ζ hk hζ f g M hg he
  have hM := hg.nonneg
  have hd := add_pos_of_nonneg_of_pos hζ (abs_pos.mpr hk)
  have h₁ : JetBound ε (fun z => ((ζ+|k|)⁻¹:ℝ) • g z) m (‖f‖+M/(ζ+|k|)) := by
    simp only [Complex.real_smul]
    refine (hg.smul _).weaken ?_
    rw [Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),mul_comm,← div_eq_mul_inv]
    exact le_add_of_nonneg_left (norm_nonneg _)
  refine hc _ (Smooth.unitPair_spec hζ hk).1 _ (abs_pos.mpr hk) _ _ f h₁
    (Smooth.equation s h hk hζ (he.mono fun _ hz => hz.2))
    (h.scalarWave_integrable s.thin (Lp.memLp f)) ?_
  exact (h.scalarWave_mass s.thin (Lp.memLp f)).trans ((graph_mass f).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg hM hd.le)) (by norm_num)))

end GsqgSingular.Band
