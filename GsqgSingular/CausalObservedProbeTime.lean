/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedIntegrability

@[expose] public section

/-!
# Time behaviour of the spatial threshold

Large-exponent probes tend to infinity along the whole trajectory.
The proof passes bounded truncations to the time face. It does
not evaluate a real integral of a nonintegrable terminal probe.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.Causal.Observed.EndMap

open Terminal StrictPeak MovingFrame

variable {α b P M s C : ℝ} {A B : ℝ → ℝ} {f z : Field} {χ : Path} {v : Velocity}
  {q : Mat → ℝ}

theorem test_continuous (o : Outcome α P f χ v z M A B) (hc : Curvature P v)
    (hq : Continuous q) {F : Field} (hF : IntegrableOn F cell)
    (h : ∀ t ∈ Icc 0 P, ∀ x ∈ cell, x ≠ 0 → ‖q (fderiv ℝ (v t) x)‖ ≤ F x) :
    (∀ t ∈ Icc 0 P, IntegrableOn (fun x => q (fderiv ℝ (v t) x)) cell) ∧
    ContinuousOn (fun t => ∫ x in cell, q (fderiv ℝ (v t) x)) (Icc 0 P) := by
  let Y (t : ℝ) (x : Point) := q (fderiv ℝ (v t) x)
  have hm (t) : AEStronglyMeasurable (Y t) (volume.restrict cell) :=
    (hq.measurable.comp (measurable_fderiv ℝ _)).aestronglyMeasurable
  have hn (t) (ht : t ∈ Icc 0 P) : ∀ᵐ x ∂volume.restrict cell, ‖Y t x‖ ≤ F x := by
    filter_upwards [ae_restrict_mem (show MeasurableSet cell from measurableSet_Icc),
      ae_restrict_of_ae almost_nonzero] with x hx hx'
    exact h t ht x hx hx'
  refine ⟨fun t ht => hF.mono' (hm t) (hn t ht),?_⟩
  intro t ht
  have ht' : ∀ᶠ u in 𝓝[Icc 0 P] t, u ∈ Icc 0 P := self_mem_nhdsWithin
  refine tendsto_integral_filter_of_dominated_convergence (F := Y) (f := Y t)
    F (Eventually.of_forall hm) (ht'.mono hn) hF ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet cell from measurableSet_Icc),
    ae_restrict_of_ae almost_nonzero] with x hx hx'
  exact (hq.continuousAt.tendsto.comp (temporal_gradient o hc (off_lattice hx hx') t ht).tendsto)

theorem probe_diverges (o : Outcome α P f χ v z M A B) (hc : Curvature P v)
    (hq : Continuous q) (hq' : ∀ W, Shear.curl W ≤ 2*q W)
    (h : ∀ᶠ l : ℝ in atTop, tailLevel C (27/40) l ≤ volume.real {x ∈ cell | 2*l < rotation (v P) x})
    (hs : 1/2 ≤ s) :
    Tendsto (fun t => ∫ x in cell, probe s (q (fderiv ℝ (v t) x))) (𝓝[<] P) atTop := by
  have hP := o.blowup.2.1
  have hs' : 0 < s := by linarith
  have ht := right_mem_Icc.mpr hP.le
  refine tendsto_atTop.2 fun R => ?_
  obtain ⟨l,hl,_,hr⟩ := (h.and (probe_growth hs R C)).exists
  let F (W : Mat) := min (probe s l) (probe s (q W))
  have hpos (W) : 0 ≤ F W := le_min (probe_pos _ _).le (probe_pos _ _).le
  have hF : Continuous F :=
    continuous_const.min ((probe_continuous hs').comp hq)
  obtain ⟨hI,hT⟩ := test_continuous o hc hF
    (F := fun _ => probe s l) (integrableOn_const isCompact_Icc.measure_ne_top)
      (fun _ _ _ _ _ => (Real.norm_of_nonneg (hpos _)).le.trans (min_le_left _ _))
  let E := {x ∈ cell | 2*l < rotation (v P) x}
  have hm : Measurable (rotation (v P)) :=
    Shear.continuous_curl.measurable.comp (measurable_fderiv ℝ _)
  have hE : MeasurableSet E := measurableSet_Icc.inter (measurableSet_lt measurable_const hm)
  have hsub : E ⊆ cell := fun _ h => h.1
  have hf : volume E ≠ ⊤ := measure_ne_top_of_subset hsub isCompact_Icc.measure_ne_top
  have hbig : R < ∫ x in cell, F (fderiv ℝ (v P) x) := by
    calc
      _ < volume.real E * probe s l := hr.trans_le
        (mul_le_mul_of_nonneg_right hl (probe_pos s l).le)
      _ = ∫ _x in E, probe s l := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ ∫ x in E, F (fderiv ℝ (v P) x) := by
        refine setIntegral_mono_on (integrableOn_const hf) ((hI P ht).mono_set hsub) hE ?_
        intro x hx
        have hz : rotation (v P) x ≤ 2*q (fderiv ℝ (v P) x) := hq' _
        exact le_min le_rfl (probe_mono hs' (by linarith only [hz,hx.2]))
      _ ≤ _ := setIntegral_mono_set (hI P ht) (Eventually.of_forall fun _ => hpos _)
        (Eventually.of_forall fun _ hx => hsub hx)
  have hlim := (hT P ht).tendsto.mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT hP) Ico_subset_Icc_self))
  filter_upwards [Ico_mem_nhdsLT hP,hlim.eventually (lt_mem_nhds hbig)] with t ht' hhi
  have hi := ((probe_continuous hs').comp (hq.comp
    ((velocity_regular o ht').continuous_fderiv one_ne_zero)))
  exact (show R < ∫ x in cell, F (fderiv ℝ (v t) x) from hhi).le.trans
    (setIntegral_mono_on (hI t (Ico_subset_Icc_self ht'))
      (hi.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
      (fun x _ => min_le_right _ _))


def ProbeLaw (P s : ℝ) (v : Velocity) (q : Mat → ℝ) : Prop :=
  (∀ t ∈ Ico 0 P, IntegrableOn (fun x => probe s (q (fderiv ℝ (v t) x))) cell) ∧
  (s < 1/2 → ContinuousOn (fun t => ∫ x in cell, probe s (q (fderiv ℝ (v t) x))) (Icc 0 P)) ∧
  (1/2 ≤ s → Tendsto (fun t => ∫ x in cell, probe s (q (fderiv ℝ (v t) x))) (𝓝[<] P) atTop)

end GsqgSingular.Causal.Observed.EndMap

namespace GsqgSingular.Causal.Observed.Diagonal

open EndMap Terminal MovingFrame

variable {α b P M s : ℝ} {A B : ℝ → ℝ} {f z : Field} {χ : Path} {v : Velocity}
  {q : Mat → ℝ}

theorem History.probe_law (h : History α b P f χ v z M A B) (hb : 0 < b) (hs : 0 < s)
    (hq : Continuous q) (hl : ∀ W, Shear.curl W ≤ 2*q W) (hu : ∀ W, q W ≤ 2*‖W‖) :
    ProbeLaw P s v q := by
  obtain ⟨C,_,he,_⟩ := h.tail_bounds hb
  have hc := h.2.2.2.2.2.2.2.1
  have ht := (probe_continuous hs).comp hq
  refine ⟨?_,?_,probe_diverges h.1 hc hq hl he⟩
  · intro t htime
    exact (ht.comp ((velocity_regular h.1 htime).continuous_fderiv one_ne_zero)).continuousOn.integrableOn_compact isCompact_Icc
  intro hs'
  obtain ⟨F,hF,h'⟩ := probe_domination hb h.2.2.2.2.2.2.1 h.1.blowup.2.1
    h.1.velocity.2.2.2.2.2.2.1 hs hs'
  exact (test_continuous h.1 hc ht hF fun t htime x hx hx' =>
    (Real.norm_of_nonneg (probe_pos _ _).le).le.trans
      ((probe_mono hs (hu _)).trans (h' t htime x hx hx'))).2

theorem History.probe_time (h : History α b P f χ v z M A B) (hb : 0 < b) (hs : 0 < s) :
    ProbeLaw P s v (fun W => ‖W‖) ∧ ProbeLaw P s v (fun W => |Shear.curl W|) :=
  ⟨h.probe_law hb hs continuous_norm (fun W => (le_abs_self _).trans (Shear.curl_le W))
    (fun W => le_mul_of_one_le_left (norm_nonneg W) one_le_two),
    h.probe_law hb hs Shear.continuous_curl.abs (fun _W =>
      (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) one_le_two)) Shear.curl_le⟩

end GsqgSingular.Causal.Observed.Diagonal
