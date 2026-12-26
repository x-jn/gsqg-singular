/- Jianuo Xu, 2026. CC BY 4.0. The closed-time coefficient differentiation
   follows Gsqg/UniformDecay.lean in x-jn/gsqg-blowup, commit
   5315524442723829cee65b04dccfa85617ac1f0a at finite regularity. -/
module

public import GsqgSingular.FirstProfileDecay

@[expose] public section

/-!
# Time derivatives on a C¹ closed slab
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set MeasureTheory Filter UniformDecay
open scoped Real ContDiff Topology

variable {S : ℝ} {θ : Path}

def COne (S : ℝ) (θ : Path) := ContDiffOn ℝ 1 θ.uncurry (Icc 0 S ×ˢ (univ : Set Point))

theorem COne.continuous {t : ℝ} (h : COne S θ) (ht : t ∈ Icc 0 S) :
    Continuous (θ t) :=
  (ContDiffOn.comp_contDiff (f := fun x : Point => (t,x)) h
    (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩)).continuous

theorem COne.time_cont (h : COne S θ) (hS : 0 < S) :
    ContinuousOn (time S θ).uncurry (Icc 0 S ×ˢ (univ : Set Point)) := by
  let A := Icc 0 S ×ˢ (univ : Set Point)
  have hc : ContDiffOn ℝ 1 (Function.uncurry fun p : ℝ × Point => fun r => θ r p.2)
      (A ×ˢ Icc 0 S) :=
    ContDiffOn.comp h (contDiffOn_snd.prodMk (contDiffOn_fst.snd))
      (fun _ hx => ⟨hx.2, trivial⟩)
  have hd : ContDiffOn ℝ 0 (fun p : ℝ × Point =>
      fderivWithin ℝ (fun r => θ r p.2) (Icc 0 S) p.1) A := by
    intro x hx
    exact ContDiffWithinAt.fderivWithin (m := 0)
      (f := fun p : ℝ × Point => fun r => θ r p.2) (g := Prod.fst)
      (hc (x, x.1) ⟨hx, hx.1⟩) contDiffWithinAt_fst
      (uniqueDiffOn_Icc hS) (by simp) hx (by exact fun _ hy => hy.1)
  exact (hd.clm_apply (contDiffOn_const (c := (1:ℝ)))).continuousOn

theorem COne.time_deriv (h : COne S θ) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Point) :
    HasDerivWithinAt (fun r => θ r x) (time S θ t x) (Icc 0 S) t := by
  have hc : ContDiffOn ℝ 1 (fun r => θ r x) (Icc 0 S) :=
    ContDiffOn.comp h (f := fun r : ℝ => (r,x)) (contDiffOn_id.prodMk contDiffOn_const)
      (fun _ hr => ⟨hr, trivial⟩)
  exact ((hc.differentiableOn (by simp)) t ht).hasDerivWithinAt

theorem COne.time_bounded (h : COne S θ) (hS : 0 < S) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 S, ∀ x ∈ cell, ‖time S θ t x‖ ≤ C := by
  have hK : IsCompact (Icc 0 S ×ˢ cell) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((h.time_cont hS).mono (Set.prod_mono Subset.rfl (subset_univ _)))
  exact ⟨C, fun t ht x hx => hC (t,x) ⟨ht, hx⟩⟩


theorem COne.coeff_bound (h : COne S θ) (hS : 0 < S) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 S, ∀ k, ‖fourier (time S θ t) k‖ ≤ C := by
  obtain ⟨C,hC⟩ := h.time_bounded hS
  refine ⟨massBound C,fun t ht => mass_bound ?_ (hC t ht)⟩
  exact continuousOn_univ.mp ((h.time_cont hS).comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨ht,trivial⟩))

theorem COne.coeff_deriv (h : COne S θ) (hS : 0 < S) (k : Mode) {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun r => fourier (θ r) k) (fourier (time S θ t) k) (Icc 0 S) t := by
  let F := fun r x => (θ r x : ℂ) * Shift.phase k x
  let G := fun r x => (time S θ r x : ℂ) * Shift.phase k x
  have hF (r) (hr : r ∈ Icc 0 S) : IntegrableOn (F r) cell :=
    ((Complex.continuous_ofReal.comp (h.continuous hr)).mul
      (Shift.continuous_phase k)).continuousOn.integrableOn_compact isCompact_Icc
  have hD (x : Point) (r) (hr : r ∈ Icc 0 S) :
      HasDerivWithinAt (fun s => F s x) (G r x) (Icc 0 S) r :=
    (h.time_deriv hr x).ofReal_comp.mul_const _
  obtain ⟨C, hC⟩ := h.time_bounded hS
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

end GsqgSingular.FirstProfile
