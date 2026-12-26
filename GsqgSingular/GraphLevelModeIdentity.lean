/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelModeJet
public import GsqgSingular.GraphKernelConcrete
public import GsqgSingular.GraphKernelSynthesis

@[expose] public section

/-!
# Identification of the periodic Taylor modes in the original labels

The horizontal crop is kept in the kernel. The exceptional horizontal
section has zero measure for every label and is removed only in
identities between integrals.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace GsqgSingular.GraphLevel.ErrorMode
open GraphKernel (labels labelDensity strip Profile Tuple greenConstant)
open Horizontal Horizontal.VerticalJet

variable {α L δ r v ω Q y : ℝ} {E : Set ℝ} {q : ℝ → ℂ}

theorem periodic_derivative (H : Period α L δ) (hr : r ≠ 0) (hv : |v| < 4) (n : ℕ) :
    iteratedDeriv n (onPeriod L (periodicKernel α δ) r) v =
      iteratedDeriv n (Riesz.G α r) v + iteratedDeriv n (periodError α L δ r) v := by
  induction n generalizing v with
  | zero => simp [periodError]
  | succ n ih =>
    have he := periodError_hasDerivAt H.ha H.hb H.hd H.hl H.hs r hv.le n
    have hg : HasDerivAt (iteratedDeriv n (Riesz.G α r))
        (iteratedDeriv (n+1) (Riesz.G α r) v) v := by
      rw [iteratedDeriv_succ]
      exact (GraphKernel.potential_iterated_differentiable α (greenConstant α)
        n (GraphKernel.off_axis hr v)).hasDerivAt
    rw [iteratedDeriv_succ]
    exact ((hg.add he).congr_of_eventuallyEq
      (show iteratedDeriv n (onPeriod L (periodicKernel α δ) r) =ᶠ[𝓝 v]
        (iteratedDeriv n (Riesz.G α r) + iteratedDeriv n (periodError α L δ r)) from
        (continuous_abs.continuousAt.eventually (gt_mem_nhds hv)).mono fun _ ht => ih ht)).deriv

variable {ι : Type*} [Fintype ι] [Nonempty ι] {k A : ι → ℝ} {a : ι → ℝ → ℂ}

theorem mode_original (H : Period α L δ) (hE : MeasurableSet E)
    (hw : ∀ t ∈ E, |y-t| ≤ 3) (hq : Profile E q Q)
    (ω : ℝ) (k : ι → ℝ) (B : Bounded a A) :
    Integrable (labelDensity (periodError α L δ) q ω k a y) (labels E) ∧
      mode α L δ q ω k a y =
        ∫ r : ℝ, ∫ t in E, labelDensity (periodError α L δ) q ω k a y (r,t) := by
  let F := density α L δ q ω k a y
  have hi := density_integrable H hq ω k B y
  have hs (z : Point) (hz : F z ≠ 0) : y-z.2 ∈ E := by
    by_contra hn
    exact hz (by simp [F,density,coefficient,hq.support _ hn])
  have hI := GraphKernel.labels_integrable hi hs hw
  have he : (fun z : Point => F (z.1,y-z.2)) =ᵐ[labels E]
      labelDensity (periodError α L δ) q ω k a y := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE)] with z ht
    have hc : Fintype.card ι - 1 + 1 = Fintype.card ι := Nat.sub_add_cancel Fintype.card_pos
    have hv : |(z.1,y-z.2).2| < 4 := (hw _ ht).trans_lt (by norm_num)
    simp only [F,density,coefficient,sub_sub_cancel,GraphKernel.delta,labelDensity,jet_apply _ _ _ _ hv,hc]
  have hL := hI.congr he
  refine ⟨hL,?_⟩
  rw [mode,GraphKernel.physical_coordinates hi hs hw,← integral_prod _ hI,← integral_prod _ hL]
  exact integral_congr_ae he

/-- The difference of the actual physical modes equals the mode already
estimated in the total-order and weighted norms. -/
theorem periodic_minus_full (H : Period α L δ) (hE : MeasurableSet E)
    (hw : ∀ t ∈ E, |y-t| ≤ 3) (hq : Profile E q Q) (B : Bounded a A)
    (hi : Integrable (GraphKernel.modeDensity α (greenConstant α) (fun _ => 1) q ω k a y) strip) :
    let per := labelDensity (onPeriod L (periodicKernel α δ)) q ω k a y
    let full := labelDensity (Riesz.G α) q ω k a y
    Integrable per (labels E) ∧ Integrable full (labels E) ∧
      ((∫ r : ℝ, ∫ t in E, per (r,t)) - ∫ r : ℝ, ∫ t in E, full (r,t)) =
        mode α L δ q ω k a y := by
  intro per full
  let err := labelDensity (periodError α L δ) q ω k a y
  obtain ⟨he,heq⟩ := mode_original H hE hw hq ω k B
  have hg : Integrable full (labels E) := (GraphKernel.mode_original_full hE hw hq.support hi).1
  have hsum : per =ᵐ[labels E] fun z => full z + err z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      ((Set.countable_singleton (0:ℝ)).ae_notMem volume),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE)] with z hr ht
    unfold per full err labelDensity
    rw [periodic_derivative H (r := z.1) hr ((hw _ ht).trans_lt (by norm_num))]
    push_cast
    ring
  have hp := (hg.add he).congr hsum.symm
  refine ⟨hp,hg,?_⟩
  rw [heq,← integral_prod _ hp,← integral_prod _ hg,← integral_prod _ he,
    integral_congr_ae hsum,integral_add hg he]
  abel

variable {m : ℕ} (T : Tuple ι m)

/-- No integrability premise is needed when the amplitudes are genuine
vertical jets and the frequency tuple has positive cardinality. -/
theorem periodic_output [DecidableEq ι] (H : Period T.α L δ) (y : domain T.ε) :
    let a := fun i => value 0 (T.u i)
    let K := onPeriod L (periodicKernel T.α δ)
    let per := labelDensity K T.q T.ω T.k a y
    let full := labelDensity (Riesz.G T.α) T.q T.ω T.k a y
    Integrable per (labels (domain T.ε)) ∧ Integrable full (labels (domain T.ε)) ∧
      ((∫ r : ℝ, ∫ t in domain T.ε, per (r,t)) -
      ∫ r : ℝ, ∫ t in domain T.ε, full (r,t)) =
        coord (domain T.ε) m 0 (output T H) y := by
  intro a K per full
  rw [output_apply]
  have hd : IsCompact (domain T.ε) := isCompact_iff_compactSpace.mpr inferInstance
  have hq : Profile (domain T.ε) T.q T.Q := by
    simpa only [iteratedDeriv_zero] using T.weight.profile (Nat.zero_le m)
  have h0 : (∑ l, (0 : Option ι → ℕ) l) ≤ m := by simp
  have hi := (T.controlled h0).integrable T.ha T.hb (GraphKernel.greenConstant_pos T.ha T.hb).le
    (χ := fun _ => 1) measurable_const (fun _ => by simp) hq y.property
  exact periodic_minus_full H hd.measurableSet (GraphKernel.domain_width T.upper y.property)
    hq (bounded T h0) hi

end GsqgSingular.GraphLevel.ErrorMode
