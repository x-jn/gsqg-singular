/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetLive

@[expose] public section

/-!
# Small real displacements from the same graph mass

The full graph and the graph frozen at the observation point both
satisfy the pointwise Taylor hypotheses. A single bound on the same
mode sum used for extracting the cutoff gives both controls.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet MeasureTheory Finset
open GraphKernel (Tuple Small)

variable {I : Type*} [Fintype I] {a m : ℕ} {B K ρ Ω u : ℝ}
    {Y : I → ℝ} {η : ℝ → ℂ}

theorem jump_measurable (T : Tuple I m) (j : I → ℕ)
    (hη : Measurable η) (x y : ℝ) :
    Measurable (realJump T η j x y) := by
  unfold realJump jumpSum
  refine Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun i _ => ?_)
  refine measurable_const.sub ?_
  unfold slot
  refine Measurable.mul (Measurable.mul ?_ (Measurable.pow_const
    (hη.comp (measurable_const.sub (measurable_const.mul measurable_fst))) _))
    ((GraphKernel.value_measurable _ _).comp (measurable_const.sub measurable_snd))
  unfold GraphKernel.phase
  fun_prop

omit [Fintype I] in
theorem slot_charge (T : Tuple I m) (i : I) (j : I → ℕ)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hΩ : 1 ≤ Ω)
    (ht : chargedInput T a K ρ Ω i ≤ u * Y i) :
    4 * Ω * (2*B)^(j i) * A T.ω (T.k i) (T.u i) ≤
      (u/2) * commMass B j Y i := by
  have hh : 1 ≤ multiplier a K ρ (T.k i) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
      (Real.one_le_exp (mul_nonneg hρ (le_min (abs_nonneg _) hK)))
  have h₀ : 8 * Ω * A T.ω (T.k i) (T.u i) ≤ u * Y i :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hh)
      (A_nonneg T.scale _ _)).trans ht
  unfold commMass
  linarith only [mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (2*B)^(j i))]

theorem jump_small (T : Tuple I m) (j : I → ℕ)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hΩ : 1 ≤ Ω) (h : T.ω ≤ Ω)
    (hη : regularMask B η) (ht : ∀ i, chargedInput T a K ρ Ω i ≤ u * Y i)
    (hr : u * ∑ i, commMass B j Y i ≤ 1/8) (x : ℝ) (y : domain T.ε) :
    Small (domain T.ε) y (1/16) (1/16) (realJump T η j x y) := by
  let H := fun i => 4 * Ω * (2*B)^(j i) * A T.ω (T.k i) (T.u i)
  have hH : ∑ i, H i ≤ 1/16 := by
    refine (sum_le_sum (s := univ)
      (fun i _ => slot_charge T i j hB hK hρ hΩ (ht i))).trans ?_
    rw [← mul_sum]
    linarith only [hr]
  have h₁ (z : Point) : |realJump T η j x y z| ≤
      ∑ i, ‖slot η (j i) (T.k i) (T.u i) x y -
        slot η (j i) (T.k i) (T.u i) (x-T.ω*z.1) (y-z.2)‖ :=
    (Complex.abs_re_le_norm _).trans (norm_sum_le _ _)
  have h₂ (z : Point) (hz : (y:ℝ)-z.2 ∈ domain T.ε) (i) :=
    slot_jump hB hη T.scale hΩ h T.upper T.order (j i) (T.k i) (T.u i) x y z hz
  refine ⟨by norm_num,by norm_num,le_rfl,?_,?_⟩
  · exact fun z hz => (h₁ z).trans ((sum_le_sum fun i _ => (h₂ z hz i).1).trans hH)
  · intro z hz
    refine (h₁ z).trans ((sum_le_sum fun i _ => (h₂ z hz i).2).trans ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hH (PV.radius_nonneg _)

end GsqgSingular.PacketBudget
