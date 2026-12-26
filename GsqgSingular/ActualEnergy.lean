module

public import GsqgSingular.Interaction
public import GsqgSingular.Wiener
public import GsqgSingular.GalerkinDefs
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-! # Differentiating all Sobolev energies of an actual periodic solution -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular
open UniformDecay Galerkin

variable {α S t : ℝ} {f : Field} {θ : Path} {u : Velocity}

/-- Difference quotients of a series on a closed interval. A summable
derivative bound dominates all slopes between two points of that interval. -/
theorem deriv_tsum_closed {F D : ℝ → Mode → ℝ} {B : Mode → ℝ}
    (hF : ∀ t ∈ Icc 0 S, Summable (F t))
    (hD : ∀ p t, t ∈ Icc 0 S → HasDerivWithinAt (fun r => F r p) (D t p) (Icc 0 S) t)
    (hB : Summable B) (hb : ∀ p t, t ∈ Icc 0 S → ‖D t p‖ ≤ B p)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun r => ∑' p, F r p) (∑' p, D t p) (Icc 0 S) t := by
  let L := 𝓝[Icc 0 S \ {t}] t
  have ev : ∀ᶠ r in L, r ∈ Icc 0 S ∧ r ≠ t := eventually_mem_nhdsWithin
  have hsl : Tendsto (fun r => ∑' p, slope (fun s => F s p) t r) L (𝓝 (∑' p, D t p)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun r p => slope (fun s => F s p) t r) hB
      (fun p => hasDerivWithinAt_iff_tendsto_slope.mp (hD p t ht)) ?_
    filter_upwards [ev] with r hr
    intro p
    have hsub := (convex_Icc 0 S).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hD p) (hb p) ht hr.1
    rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀
      (norm_pos_iff.mpr (sub_ne_zero.mpr hr.2)), mul_comm]
    exact hsub
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply hsl.congr'
  filter_upwards [ev] with r hr
  simp only [slope_def_module]
  rw [((hF r hr.1).sub (hF t ht)).tsum_const_smul, (hF r hr.1).tsum_sub (hF t ht)]

theorem Solves.rhs_eq_time (h : Solves α f S θ u) (ht : t ∈ Icc 0 S) (k : Mode) :
    rhs α (fourier (θ t)) (fourier (θ t)) k = fourier (time S θ t) k := by
  have hr : Regular S θ := ⟨h.positive, h.smooth, h.periodic⟩
  have hu := uniqueDiffOn_Icc h.positive t ht
  exact ((h.coeff_ode ht k).derivWithin hu).symm.trans ((hr.coeff_deriv k ht).derivWithin hu)

theorem Solves.hs_derivative (h : Solves α f S θ u) (m : ℕ) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun r => hsEnergy m (fourier (θ r)))
      (energyRate α m (fourier (θ t))) (Icc 0 S) t := by
  have hr : Regular S θ := ⟨h.positive, h.smooth, h.periodic⟩
  obtain ⟨B, hB, hb⟩ := hr.bound (2 * m)
  obtain ⟨C, hC⟩ := hr.time_reg.envelope_bound 0
  refine deriv_tsum_closed (F := fun s k => hsWeight m k * ‖fourier (θ s) k‖ ^ 2)
    (D := fun s k => 2 * hsWeight m k *
      (star (fourier (θ s) k) * rhs α (fourier (θ s)) (fourier (θ s)) k).re)
    (fun _ hs => Wiener.summable_hs (hr.slice hs) m) ?_
    ((hB.mul_right C).mul_left 2) ?_ ht
  · intro k s hs
    refine ((h.coeff_ode hs k).norm_sq.const_mul (hsWeight m k)).congr_deriv ?_
    rw [Complex.inner, Complex.star_def, mul_comm (rhs α _ _ k)]
    ring
  · intro k s hs
    have hn : 0 ≤ hsWeight m k := by unfold hsWeight; positivity
    have h₁ := (mul_le_mul_of_nonneg_right ((Wiener.hsWeight_eq m k).trans_le
      (Decay.sobolevWeight_le m k)) (norm_nonneg _)).trans (hb k s hs)
    have h₂ := (Decay.norm_fourier_le (time S θ s) k).trans (hC s hs)
    rw [h.rhs_eq_time hs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * hsWeight m k)]
    refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans ?_
    rw [norm_mul, norm_star, mul_assoc, ← mul_assoc (hsWeight m k)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (norm_nonneg _)
      ((mul_nonneg hn (norm_nonneg _)).trans h₁)) (by norm_num)

theorem Solves.hs_continuous (h : Solves α f S θ u) (m : ℕ) :
    ContinuousOn (fun r => hsEnergy m (fourier (θ r))) (Icc 0 S) :=
  fun _ ht => (h.hs_derivative m ht).continuousWithinAt

end GsqgSingular
