/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/UniformDecay.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.Decay
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Time differentiation of Fourier coefficients on the closed solution slab

In `ou:local`, a smooth path has uniformly summable Fourier moments of
each of its time derivatives. At time zero and at the right endpoint
the derivatives and difference quotients are taken within the interval.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.UniformDecay

structure Regular (S : ℝ) (θ : Path) : Prop where
  positive : 0 < S
  smooth : ContDiffOn ℝ ∞ θ.uncurry (Icc 0 S ×ˢ (univ : Set Point))
  periodic : ∀ t ∈ Icc 0 S, Periodic (θ t)

def time (S : ℝ) (θ : Path) : Path :=
  fun t x => derivWithin (fun r => θ r x) (Icc 0 S) t

def spatial (v : Point) (θ : Path) : Path :=
  fun t x => fderiv ℝ (θ t) x v

namespace Regular

variable {S : ℝ} {θ : Path}

theorem slice (h : Regular S θ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    SmoothPeriodic (θ t) :=
  ⟨h.smooth.comp_contDiff (f := fun x : Point => (t,x))
    (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, trivial⟩), h.periodic _ ht⟩

theorem spatial_reg (h : Regular S θ) (v : Point) : Regular S (spatial v θ) where
  positive := h.positive
  smooth := (ContDiffOn.fderiv_right (n := ∞) (f := θ) isOpen_univ h.smooth).clm_apply
    contDiffOn_const
  periodic _ ht := (Decay.smooth_periodic_deriv (h.slice ht) v).2

theorem time_reg (h : Regular S θ) : Regular S (time S θ) where
  positive := h.positive
  smooth := by
    let A := Icc 0 S ×ˢ (univ : Set Point)
    have hc : ContDiffOn ℝ ∞ (Function.uncurry fun p : ℝ × Point => fun r => θ r p.2)
        (A ×ˢ Icc 0 S) :=
      h.smooth.comp (contDiffOn_snd.prodMk (contDiffOn_fst.snd))
        (fun _ hx => ⟨hx.2, trivial⟩)
    have hd : ContDiffOn ℝ ∞ (fun p : ℝ × Point =>
        fderivWithin ℝ (fun r => θ r p.2) (Icc 0 S) p.1) A := by
      intro x hx
      exact ContDiffWithinAt.fderivWithin (m := ∞)
        (f := fun p : ℝ × Point => fun r => θ r p.2) (g := Prod.fst)
        (hc (x, x.1) ⟨hx, hx.1⟩) contDiffWithinAt_fst
        (uniqueDiffOn_Icc h.positive) (by simp) hx (by exact fun _ hy => hy.1)
    exact hd.clm_apply contDiffOn_const
  periodic t ht x k :=
    derivWithin_congr (fun r hr => h.periodic r hr x k) (h.periodic t ht x k)

theorem time_deriv (h : Regular S θ) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Point) :
    HasDerivWithinAt (fun r => θ r x) (time S θ t x) (Icc 0 S) t := by
  have hc : ContDiffOn ℝ ∞ (fun r => θ r x) (Icc 0 S) :=
    h.smooth.comp (f := fun r : ℝ => (r,x)) (contDiffOn_id.prodMk contDiffOn_const)
      (fun _ hr => ⟨hr, trivial⟩)
  exact ((hc.differentiableOn (by simp)) t ht).hasDerivWithinAt

theorem bounded (h : Regular S θ) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 S, ∀ x ∈ cell, ‖θ t x‖ ≤ C := by
  have hK : IsCompact (Icc 0 S ×ˢ cell) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (h.smooth.continuousOn.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  exact ⟨C, fun t ht x hx => hC (t,x) ⟨ht, hx⟩⟩

theorem envelope_bound (h : Regular S θ) (m : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 S, Decay.envelope m (θ t) ≤ C := by
  induction m generalizing θ with
  | zero =>
    obtain ⟨C, hC⟩ := h.bounded
    refine ⟨((2 * π) ^ 2)⁻¹ * ∫ _ : Point in cell, C, fun t ht => ?_⟩
    rw [Decay.envelope]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact setIntegral_mono_on
      ((h.slice ht).1.continuous.norm.continuousOn.integrableOn_compact isCompact_Icc)
      (continuousOn_const.integrableOn_compact isCompact_Icc) measurableSet_Icc (hC t ht)
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih h
    obtain ⟨X, hX⟩ := ih (h.spatial_reg (1,0))
    obtain ⟨Y, hY⟩ := ih (h.spatial_reg (0,1))
    exact ⟨C + X + Y, fun t ht => by
      rw [Decay.envelope]
      exact add_le_add (add_le_add (hC t ht) (hX t ht)) (hY t ht)⟩

theorem bound (h : Regular S θ) (m : ℕ) :
    ∃ B : Mode → ℝ, Summable B ∧
      ∀ k, ∀ t ∈ Icc 0 S, Decay.weight k ^ m * ‖fourier (θ t) k‖ ≤ B k := by
  obtain ⟨C, hC⟩ := h.envelope_bound (m+4)
  refine ⟨_, Decay.summable_plane.mul_left C, fun k t ht => ?_⟩
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos (Decay.weight_pos k) _)]
  calc
    _ = Decay.weight k ^ (m+4) * ‖fourier (θ t) k‖ := by rw [pow_add]; ring
    _ ≤ C := (Decay.rapid (h.slice ht) _ _).trans (hC t ht)

/-- Closed-interval differentiation under the integral. Uniform bounds on
the compact cell control the difference quotients, including one-sided ones. -/
theorem coeff_deriv (h : Regular S θ) (k : Mode) {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun r => fourier (θ r) k) (fourier (time S θ t) k) (Icc 0 S) t := by
  let F := fun r x => (θ r x : ℂ) * Shift.phase k x
  let G := fun r x => (time S θ r x : ℂ) * Shift.phase k x
  have hF (r) (hr : r ∈ Icc 0 S) : IntegrableOn (F r) cell :=
    ((Complex.continuous_ofReal.comp (h.slice hr).1.continuous).mul
      (Shift.continuous_phase k)).continuousOn.integrableOn_compact isCompact_Icc
  have hD (x : Point) (r) (hr : r ∈ Icc 0 S) :
      HasDerivWithinAt (fun s => F s x) (G r x) (Icc 0 S) r :=
    (h.time_deriv hr x).ofReal_comp.mul_const _
  obtain ⟨C, hC⟩ := h.time_reg.bounded
  let l := 𝓝[Icc 0 S \ {t}] t
  have ev : ∀ᶠ r in l, r ∈ Icc 0 S ∧ r ≠ t := eventually_mem_nhdsWithin
  have hsl : Tendsto (fun r => ∫ x in cell, slope (fun s => F s x) t r) l
      (𝓝 (∫ x in cell, G t x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      (integrableOn_const (isCompact_Icc.measure_ne_top)) ?_
    · filter_upwards [ev] with r hr
      simp only [slope_def_module]
      exact (Integrable.smul (r-t)⁻¹ ((hF _ hr.1).sub (hF t ht))).aestronglyMeasurable
    · filter_upwards [ev] with r hr
      filter_upwards [ae_restrict_mem (μ := volume) (s := cell) measurableSet_Icc] with x hx
      have hg (s) (hs : s ∈ Icc 0 S) : ‖G s x‖ ≤ C := by
        simpa [G, Shift.phase, Complex.norm_exp] using hC s hs x hx
      have hsub := (convex_Icc 0 S).norm_image_sub_le_of_norm_hasDerivWithin_le
        (hD x) hg ht hr.1
      rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀
        (norm_pos_iff.mpr (sub_ne_zero.mpr hr.2)), mul_comm]
      exact hsub
    · exact Eventually.of_forall fun x => hasDerivWithinAt_iff_tendsto_slope.mp (hD x t ht)
  have hd : HasDerivWithinAt (fun r => ∫ x in cell, F r x) (∫ x in cell, G t x)
      (Icc 0 S) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    apply hsl.congr'
    filter_upwards [ev] with r hr
    simp only [slope_def_module, integral_smul, integral_sub (hF _ hr.1) (hF t ht)]
  exact hd.const_smul (((2 * π)^2)⁻¹ : ℝ)

/-- All derivatives are transforms of the corresponding time derivatives.
Iterating `time` does not impose any regularity beyond the time interval. -/
theorem coeff_iterated (h : Regular S θ) (n : ℕ) (k : Mode) {t : ℝ} (ht : t ∈ Icc 0 S) :
    iteratedDerivWithin n (fun r => fourier (θ r) k) (Icc 0 S) t =
      fourier (((time S)^[n] θ) t) k := by
  induction n generalizing θ with
  | zero => rw [iteratedDerivWithin_zero]; rfl
  | succ n ih =>
    rw [iteratedDerivWithin_succ', Function.iterate_succ_apply]
    refine (iteratedDerivWithin_congr ?_ ht).trans (ih h.time_reg)
    exact fun x hx => (h.coeff_deriv k hx).derivWithin (uniqueDiffOn_Icc h.positive _ hx)

theorem iterate_time (h : Regular S θ) (n : ℕ) : Regular S ((time S)^[n] θ) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.time_reg

theorem coeff_smooth (h : Regular S θ) (k : Mode) :
    ContDiffOn ℝ ∞ (fun t => fourier (θ t) k) (Icc 0 S) := by
  have hd (n : ℕ) : DifferentiableOn ℝ
      (iteratedDerivWithin n (fun t => fourier (θ t) k) (Icc 0 S)) (Icc 0 S) :=
    DifferentiableOn.congr (f := fun t => fourier (((time S)^[n] θ) t) k)
      (fun _ ht => ((h.iterate_time n).coeff_deriv k ht).differentiableWithinAt)
      (fun _ ht => h.coeff_iterated n k ht)
  exact contDiffOn_of_continuousOn_differentiableOn_deriv
    (fun n _ => (hd n).continuousOn) (fun n _ => hd n)

theorem moments (h : Regular S θ) (m n : ℕ) :
    ∃ B : Mode → ℝ, Summable B ∧ ∀ k, ∀ t ∈ Icc 0 S,
      Decay.weight k ^ m * ‖iteratedDerivWithin n (fun t => fourier (θ t) k) (Icc 0 S) t‖ ≤ B k := by
  obtain ⟨B, hb, hu⟩ := (h.iterate_time n).bound m
  exact ⟨B, hb, fun k t ht => by rw [h.coeff_iterated n k ht]; exact hu k t ht⟩

end Regular
end GsqgSingular.UniformDecay
