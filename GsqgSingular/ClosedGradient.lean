/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.ClosedHolder

@[expose] public section

/-! # Hölder bounds for the continuous scalar gradient -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.ClosedTrace

open Set Metric Filter MeasureTheory
open StripLimit (closeScalar gradient)
open scoped Topology ENNReal ContDiff
variable {T S t α β γ M : ℝ} {f z : Field} {θ : Path} {u v : Velocity}
  {A B : ℝ → ℝ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

open StripLimit StrictPeak

theorem regular_gradient
    (hd : ContDiffOn ℝ ∞ θ.uncurry (Icc 0 T ×ˢ (univ : Set Point))) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Point => gradient (θ z.1) z.2)
      (Icc 0 T ×ˢ (univ : Set Point)) := by
  have h := ContDiffOn.fderiv_right (n := ∞) (f := θ) isOpen_univ hd
  exact (h.clm_apply (contDiffOn_const (c := ((1,0) : Point)))).prodMk
    (h.clm_apply (contDiffOn_const (c := ((0,1) : Point))))

theorem periodic_gradient (hp : Periodic f) : Periodic (gradient f) := by
  intro x k
  simp only [gradient,Quotient.periodic_fderiv hp x k]

theorem smooth_prefix (o : Outcome α T f θ u z M A B) (s : ℝ) (hs : 0 < s) (h : s < T) :
    Solves α f s (closeScalar T θ z) u := by
  have hsol := o.maximal.solves s hs
    (((ENNReal.ofReal_lt_ofReal_iff o.blowup.2.1).mpr h).trans_eq o.blowup.2.2.1.symm)
  have he : EqOn (closeScalar T θ z) θ (Icc 0 s) :=
    fun _ ht => ite_eq_left (ht.2.trans_lt h)
  exact Lifetime.congr hsol he (fun _ _ => rfl)


theorem scalar (o : Outcome α T f θ u z M A B) :
    ContinuousSlices T (closeScalar T θ z) ∧
    ContinuousSlices T (fun t => fderiv ℝ (closeScalar T θ z t)) := by
  constructor
  · refine close_slices (fun s hs h => uniform_slices
      (smooth_prefix o s hs h).smooth.continuousOn (smooth_prefix o s hs h).periodic) ?_
    refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
    filter_upwards [self_mem_nhdsWithin, Metric.tendstoUniformly_iff.mp o.trace δ hδ]
      with t ht ht'
    simpa only [closeScalar,lt_self_iff_false,ite_false,ite_eq_left (show t < T from ht)]
      using ht'
  · refine close_slices (fun s hs h => uniform_slices
      (ContDiffOn.fderiv_right (n := ∞) (f := closeScalar T θ z) isOpen_univ
        (smooth_prefix o s hs h).smooth).continuousOn
      (fun t ht => Quotient.periodic_fderiv ((smooth_prefix o s hs h).periodic t ht))) ?_
    refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
    filter_upwards [self_mem_nhdsWithin, Metric.tendstoUniformly_iff.mp o.derivative δ hδ]
      with t ht ht'
    simpa only [closeScalar,lt_self_iff_false,ite_false,ite_eq_left (show t < T from ht)]
      using ht'

theorem gradient_uniform (h : ContinuousSlices T (fun t => fderiv ℝ (θ t))) :
    ContinuousSlices T (fun t => gradient (θ t)) := by
  intro t ht
  refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp (h _ ht) δ hδ] with s hs
  intro x

  have hL : ‖fderiv ℝ (θ t) x - fderiv ℝ (θ s) x‖ < δ := by
    simpa only [dist_eq_norm] using hs x
  let L := fderiv ℝ (θ t) x - fderiv ℝ (θ s) x
  have hxy (y : Point) (hy : ‖y‖ = 1) : ‖L y‖ < δ :=
    (L.le_opNorm y).trans_lt (by rw [hy,mul_one]; exact hL)
  simp only [gradient,dist_eq_norm]
  exact max_lt (hxy (1,0) (by simp [Prod.norm_def]))
    (hxy (0,1) (by simp [Prod.norm_def]))

theorem scalar_holder (hu : α ≤ 2) (o : Outcome α T f θ u z M A B)
    (hg : γ ∈ Ioo 0 (α-1)) :
    Holder T γ (fun t => gradient (closeScalar T θ z t)) := by
  refine interpolate (gradient_uniform (scalar o).2) (α := α-1) ?_ hg
  intro β hβ
  obtain ⟨β',hl,hu'⟩ := exists_between hβ.2
  refine bound_up_to_end (M := A β) o.blowup.2.1
    ⟨hβ.1,hβ.2.trans_le (by linarith only [hu])⟩ (fun s hs h =>
    regular_gradient (smooth_prefix o s hs h).smooth) ?_ ?_ ?_
  · intro t ht
    obtain ⟨s,hts,hst⟩ := exists_between ht.2
    exact periodic_gradient ((smooth_prefix o s (ht.1.trans_lt hts) hst).periodic
      _ ⟨ht.1,hts.le⟩)

  · simpa only [closeScalar,lt_self_iff_false,ite_false] using o.holder β hβ
  · intro δ hδ
    filter_upwards [self_mem_nhdsWithin,
      o.seminorm β' ⟨hβ.1.trans hl,hu'⟩ β hβ.1.le hl δ hδ] with t ht ht'
    simpa only [closeScalar,lt_self_iff_false,ite_false,ite_eq_left (show t < T from ht)]
      using ht'

theorem velocity_holder (o : Outcome α T f θ u z M A B) (hg : γ ∈ Ioo (0:ℝ) 1) :
    Holder T γ u := by
  obtain ⟨hc,hp,_,_,_,hb,_⟩ := o.velocity
  refine interpolate (uniform_slices hc hp) (α := 1) ?_ hg
  intro β hβ
  refine ⟨max 1 (B β),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro t ht x y
  exact (hb β hβ _ ht x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg dist_nonneg _))

end GsqgSingular.ClosedTrace
