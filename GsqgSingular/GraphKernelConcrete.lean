/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelVariation
public import GsqgSingular.GraphKernelExpansion
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-!
# Physical height variables and the finite cutoff

The original integrand of (nl:multi) uses the differentiated physical
kernel, including its two cutoff factors. The comparison with the
fixed strip is made in L¹ before integration.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace GsqgSingular.GraphKernel

variable {α c Q y ω d : ℝ} {ρ χ : ℝ → ℝ} {q : ℝ → ℂ} {K : ℝ → ℝ → ℝ}

open scoped ContDiff in
/-- All cutoff conditions imposed on ρ in the graph equation. -/
structure Window (ρ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  even : Function.Even ρ
  range : ∀ t, ρ t ∈ Icc (0:ℝ) 1
  one : ∀ t, |t| ≤ 1/2 → ρ t = 1
  zero : ∀ t, 1 ≤ |t| → ρ t = 0

theorem window_exists : ∃ ρ, Window ρ := by
  let g : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  refine ⟨g, g.contDiff, g.neg, fun _ => ⟨g.nonneg,g.le_one⟩, ?_, ?_⟩
  · intro t ht
    exact g.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq,g] using ht)
  · intro t ht
    exact g.zero_of_le_dist (by simpa [Real.dist_eq,g] using ht)

theorem Window.bound (h : Window ρ) (r : ℝ) : |ρ r| ≤ 1 :=
  (abs_of_nonneg (h.range r).1).trans_le (h.range r).2

theorem Window.scaled_one (h : Window ρ) (hd : 0 < d) (r : ℝ) (hr : |r| ≤ d/2) :
    ρ (r/d) = 1 := by
  refine h.one _ ?_
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
  linarith

/-- A single logarithmic derivative bound works for every cutoff radius. -/
theorem Window.log_bound (h : Window ρ) : ∃ D, ∀ d : ℝ, LogCutoff (fun r => ρ (r/d)) D := by
  have h₀ : ContDiff ℝ 1 ρ := h.smooth.of_le (by simp)
  have hc := continuous_id.mul h₀.continuous_deriv_one
  obtain ⟨D,hD⟩ := (show IsCompact (Icc (-1:ℝ) 1) from isCompact_Icc).exists_bound_of_continuousOn
    hc.continuousOn
  have hl : LogCutoff ρ |D| := by
    refine ⟨h₀.differentiable one_ne_zero, h.bound, abs_nonneg _, ?_⟩
    intro r
    by_cases hr : |r| ≤ 1
    · exact (hD r (abs_le.mp hr)).trans (le_abs_self _)
    · have he : ρ =ᶠ[𝓝 r] fun _ => 0 := by
        filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds (not_le.mp hr))]
          with t ht using h.zero _ ht.le
      rw [he.deriv_eq]
      simp
  exact ⟨|D|,hl.rescale⟩

theorem Window.tail_formula (h : Window ρ) (ha : 1 < α) (hd : 8 ≤ d) :
    let w := fun z : Point => if ρ (z.1/d) = 1 then 0 else majorant α z
    Integrable w strip ∧
      (∫ z, w z ∂strip) ≤ 12*(1+1/(α-1))*2^(α-1)*d^(-(α-1)) := by
  intro w
  have hd' : 0 < d := by linarith
  have hr := half_pos hd'
  have hw : Measurable w := Measurable.ite
    ((h.smooth.continuous.measurable.comp (measurable_fst.div_const d))
      (measurableSet_singleton 1)) measurable_const (majorant_measurable α)
  have hle (z : Point) : ‖w z‖ ≤ tail α (d/2) z.1 := by
    unfold w
    split
    · rw [norm_zero]
      exact Real.rpow_nonneg (le_max_of_le_left hr.le) _
    · rename_i hn
      rw [Real.norm_of_nonneg (majorant_nonneg _ _)]
      exact majorant_le_tail ha hr ((not_le.mp (mt (h.scaled_one hd' _) hn)).le.trans
        (abs_first_le_radius ..))
  have hi : Integrable (fun z : Point => tail α (d/2) z.1) strip := (tail_mass ha hr).1.comp_fst _
  have hwi := hi.mono' hw.aestronglyMeasurable (Eventually.of_forall hle)
  refine ⟨hwi, (integral_mono hwi hi (fun z => (le_abs_self _).trans (hle z))).trans_eq ?_⟩
  rw [integral_tail ha hr, tailMass, Real.div_rpow hd'.le (by norm_num),
    show 1-α = -(α-1) by ring, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul]
  ring

/-- Integrable near zero by the full vertical integral and at infinity
by the finite length of the primitive. This estimate applies to the
actual cutoff primitive for every admissible window. -/
theorem primitive_min (ha : 1 < α) (hK : Agrees K α c χ) (hχ : ∀ r, |χ r| ≤ 1)
    {r v : ℝ} (hr : r ≠ 0) (hv : |v| ≤ 4) :
    |primitive K r v| ≤ |c| * min (tailMass α |r|) (4 * |r|^(-α)) := by
  rw [hK r hr v hv, abs_mul, mul_min_of_nonneg _ _ (abs_nonneg _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hχ _)).trans ?_
  have hp (t : ℝ) : ‖potential α c r t‖ = |c| * majorant α (t,r) := by
    simp only [potential, norm_mul, Real.norm_eq_abs, majorant, add_comm (r^2) (t^2),
      rpow_radius, abs_of_nonneg (Real.rpow_nonneg (PV.radius_nonneg _) _)]
  rw [primitive, ← Real.norm_eq_abs]
  refine le_min ?_ ?_
  · obtain ⟨hi,hb⟩ := horizontal_majorant ha hr
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    simp_rw [hp]
    refine (setIntegral_le_integral (hi.const_mul |c|)
      (Eventually.of_forall fun t => mul_nonneg (abs_nonneg _) (majorant_nonneg α (t,r)))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  · have hl (t : ℝ) : ‖potential α c r t‖ ≤ |c| * |r|^(-α) := by
      rw [hp]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hr) (abs_second_le_radius t r)
          (by linarith)) (abs_nonneg _)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t _ => hl t)).trans ?_
    rw [sub_zero, mul_assoc, mul_comm _ |v|]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hv (Real.rpow_nonneg (abs_nonneg _) _)) (abs_nonneg _)

abbrev labels (E : Set ℝ) := (volume : Measure ℝ).prod (volume.restrict E)

variable {E : Set ℝ}

/-- The zero extension in the vertical separation makes the strip
integral an ordinary full-plane integral. -/
theorem labels_integrable {F : Point → ℂ} (hi : Integrable F strip)
    (hs : ∀ z, F z ≠ 0 → y-z.2 ∈ E) (hE : ∀ t ∈ E, |y-t| ≤ 3) :
    Integrable (fun z : Point => F (z.1,y-z.2)) (labels E) := by
  have hS : Function.support F ⊆ univ ×ˢ Icc (-3:ℝ) 3 := by
    intro z hz
    exact ⟨mem_univ _, abs_le.mp (by simpa using hE _ (hs z hz))⟩
  have hp : Integrable F ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    apply (integrableOn_iff_integrable_of_support_subset hS).mp
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
    exact hi
  have hm : MeasurePreserving (Prod.map (id : ℝ → ℝ) (fun t => y-t))
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have hh := (volume : Measure ℝ).measurePreserving_sub_left y
    refine ⟨by fun_prop, ?_⟩
    rw [← Measure.map_prod_map _ _ measurable_id hh.measurable, Measure.map_id, hh.map_eq]
  have hI := hm.integrable_comp_of_integrable hp
  have hIE := hI.integrableOn (s := univ ×ˢ E)
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hIE
  exact hIE

variable {ι : Type*} [Fintype ι] [Nonempty ι] {k : ι → ℝ} {a : ι → ℝ → ℂ}

def labelDensity (K : ℝ → ℝ → ℝ) (q : ℝ → ℂ) (ω : ℝ)
    (k : ι → ℝ) (a : ι → ℝ → ℂ) (y : ℝ) (z : Point) : ℂ :=
  -(q z.2 * (↑(iteratedDeriv (Fintype.card ι - 1) (K z.1) (y-z.2)) : ℂ)) /
    ((Fintype.card ι).factorial : ℂ) *
    ∏ i, (a i y - Complex.exp (Complex.I * (↑(-(ω * k i * z.1)) : ℂ)) * a i z.2)

/-- The exact physical-coordinate version of (nl:multi), with all
absolute integral assertions made before any exchange of variables. -/
theorem mode_original (hE : MeasurableSet E) (hw : ∀ t ∈ E, |y-t| ≤ 3)
    (hs : ∀ t ∉ E, q t = 0)
    (hK : ∀ n : ℕ, ∀ r v : ℝ, |v| ≤ 3 →
      iteratedDeriv n (K r) v = χ r * iteratedDeriv n (potential α c r) v)
    (hi : Integrable (modeDensity α c χ q ω k a y) strip) :
    Integrable (labelDensity K q ω k a y) (labels E) ∧
      mode α c χ q ω k a y = ∫ r : ℝ, ∫ t in E, labelDensity K q ω k a y (r,t) := by
  let F := modeDensity α c χ q ω k a y
  have hs' (z : Point) (hz : F z ≠ 0) : y-z.2 ∈ E := by
    by_contra hn
    exact hz (by simp [F,modeDensity,coefficient,hs _ hn])
  have hI := labels_integrable hi hs' hw
  have he : (fun z : Point => F (z.1,y-z.2)) =ᵐ[labels E] labelDensity K q ω k a y := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        ((Set.countable_singleton (0:ℝ)).ae_notMem volume),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE)] with z hr ht
    have hz : (z.1, y-z.2) ≠ (0:Point) := off_axis (r := z.1) hr (y-z.2)
    have hc : Fintype.card ι - 1 + 1 = Fintype.card ι :=
      Nat.sub_add_cancel Fintype.card_pos
    simp only [F, modeDensity, coefficient, ite_eq_right hz, sub_sub_cancel, delta,
      labelDensity, hK _ _ _ (hw _ ht), hc]
  have hL := hI.congr he
  refine ⟨hL, ?_⟩
  rw [mode, physical_coordinates hi hs' hw, ← integral_prod _ hI, ← integral_prod _ hL]
  exact integral_congr_ae he

theorem mode_original_full (hE : MeasurableSet E) (hw : ∀ t ∈ E, |y-t| ≤ 3)
    (hs : ∀ t ∉ E, q t = 0)
    (hi : Integrable (modeDensity α c (fun _ => 1) q ω k a y) strip) :
    Integrable (labelDensity (potential α c) q ω k a y) (labels E) ∧
      mode α c (fun _ => 1) q ω k a y =
        ∫ r : ℝ, ∫ t in E, labelDensity (potential α c) q ω k a y (r,t) :=
  mode_original hE hw hs (fun _ _ _ _ => (one_mul _).symm) hi

theorem mode_original_cutoff (hE : MeasurableSet E) (hw : ∀ t ∈ E, |y-t| ≤ 3)
    (hs : ∀ t ∉ E, q t = 0) (hρ : Window ρ) (hd : 8 ≤ d)
    (hi : Integrable (modeDensity α c (fun r => ρ (r/d)) q ω k a y) strip) :
    Integrable (labelDensity (cutoff ρ d α c) q ω k a y) (labels E) ∧
      mode α c (fun r => ρ (r/d)) q ω k a y =
        ∫ r : ℝ, ∫ t in E, labelDensity (cutoff ρ d α c) q ω k a y (r,t) :=
  mode_original hE hw hs (fun n r _ hv => cutoff_deriv_eq n α c r hρ.one hd
    (lt_of_le_of_lt hv (by norm_num))) hi

end GsqgSingular.GraphKernel
