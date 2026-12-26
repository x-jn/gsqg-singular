/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffContinuous
public import GsqgSingular.StrictPeakScale

@[expose] public section

/-! # Uniform continuity in time for periodic functions -/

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

variable {E : Type*} [NormedAddCommGroup E] {F : ℝ → Point → E}

def ContinuousSlices (T : ℝ) (F : ℝ → Point → E) : Prop :=
  ∀ t ∈ Icc 0 T, TendstoUniformly F (F t) (𝓝[Icc 0 T] t)

theorem uniform_slices
    (hc : ContinuousOn F.uncurry (Icc 0 T ×ˢ (univ : Set Point)))
    (hp : ∀ t ∈ Icc 0 T, Periodic (F t)) : ContinuousSlices T F := by
  intro t ht
  have hu : TendstoUniformlyOn F (F t) (𝓝[Icc 0 T] t) cell := by
    rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (show IsCompact cell from isCompact_Icc), tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro x hx
    have h := hc.mono (Set.prod_mono_right (subset_univ cell))
    have h₁ : Tendsto F.uncurry (𝓝[Icc 0 T ×ˢ cell] (t,x)) (𝓝 (F t x)) :=
      h (x := (t,x)) ⟨ht,hx⟩
    rw [nhdsWithin_prod_eq] at h₁

    have h₂ : Tendsto (F t) (𝓝[cell] x) (𝓝 (F t x)) :=
      (ContinuousOn.uncurry_left t ht h) x hx
    exact ((h₂.comp tendsto_snd).prodMk_nhds h₁).mono_right (nhds_le_uniformity (F t x))
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  filter_upwards [self_mem_nhdsWithin, Metric.tendstoUniformlyOn_iff.mp hu ε he]
    with s hs he'
  intro x
  obtain ⟨y,hy,k,rfl⟩ := Quotient.exists_cell x
  rw [hp s hs y k,hp t ht y k]
  exact he' y hy

theorem uniform_bound
    (hc : ContinuousOn F.uncurry (Icc 0 T ×ˢ (univ : Set Point)))
    (hp : ∀ t ∈ Icc 0 T, Periodic (F t)) :
    ∃ C > 0, ∀ t ∈ Icc 0 T, ∀ x, ‖F t x‖ ≤ C := by
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod (show IsCompact cell from isCompact_Icc)
    ).exists_bound_of_continuousOn (hc.mono (Set.prod_mono_right (subset_univ cell)))
  refine ⟨max K 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro t ht x
  obtain ⟨y,hy,k,rfl⟩ := Quotient.exists_cell x
  rw [hp t ht y k]
  exact (hK (t,y) ⟨ht,hy⟩).trans (le_max_left _ _)


variable [NormedSpace ℝ E]

theorem regular_holder (hd : ContDiffOn ℝ ∞ F.uncurry (Icc 0 T ×ˢ (univ : Set Point)))
    (hp : ∀ t ∈ Icc 0 T, Periodic (F t)) (hb : 0 < β) (hu : β ≤ 1) :
    ∃ C > 0, ∀ t ∈ Icc 0 T, ∀ x y, dist (F t x) (F t y) ≤ C * dist x y ^ β := by
  obtain ⟨K,hK,h₀⟩ := uniform_bound hd.continuousOn hp
  have h₁ := (ContDiffOn.fderiv_right (n := ∞) (f := F) isOpen_univ hd).continuousOn
  obtain ⟨D,hD,hD'⟩ := uniform_bound (F := fun t => fderiv ℝ (F t)) h₁
    fun t ht => Quotient.periodic_fderiv (hp t ht)
  refine ⟨max D (K+K),hD.trans_le (le_max_left _ _),?_⟩
  intro t ht x y
  have hF : ContDiff ℝ ∞ (F t) := hd.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩)
  rcases le_total (dist x y) 1 with h | h
  · have hxy := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hF.differentiable (by simp) z) (fun z _ => hD' t ht z) (mem_univ y) (mem_univ x)
    rw [← dist_eq_norm,← dist_eq_norm] at hxy

    apply hxy.trans
    refine mul_le_mul (le_max_left _ _) ?_ dist_nonneg (hD.le.trans (le_max_left _ _))
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
      (dist_nonneg (x := x) (y := y)) h hb.le hu
  have hxy : dist (F t x) (F t y) ≤ K+K :=
    (dist_le_norm_add_norm _ _).trans (add_le_add (h₀ t ht x) (h₀ t ht y))
  exact (hxy.trans (le_max_right _ _)).trans
    (le_mul_of_one_le_right (hD.le.trans (le_max_left _ _)) (Real.one_le_rpow h hb.le))

end GsqgSingular.ClosedTrace
