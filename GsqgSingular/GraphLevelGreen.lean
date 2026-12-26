/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelIBP

@[expose] public section

/-!
# The principal-value statement for both Green kernels of (nl:level)
-/

noncomputable section

namespace GsqgSingular.GraphLevel

open Set Filter MeasureTheory PV PV.Convolution
open scoped ContDiff Topology

variable {α d e t M : ℝ} {p lam ρ : ℝ → ℝ} {I : Set ℝ} {Z : Event → ℝ}

/-- Product cutoff with the same factor on both physical coordinates. -/
def squareCutoff (ρ : ℝ → ℝ) (d : ℝ) (z : Point) := ρ (z.1/d) * ρ (z.2/d)

theorem squareCutoff_C1 (hc : ContDiff ℝ 1 ρ) (d : ℝ) : ContDiff ℝ 1 (squareCutoff ρ d) :=
  (hc.comp (contDiff_fst.div_const d)).mul (hc.comp (contDiff_snd.div_const d))

theorem squareCutoff_bound (hc : ContDiff ℝ 1 ρ) (hs : ∀ v, 1 ≤ |v| → ρ v = 0)
    (hd : 0 < d) : ∃ B, ∀ z : Point, radius z * ‖fderiv ℝ (squareCutoff ρ d) z‖ ≤ B := by
  have hc' : Continuous (fun z => radius z * ‖fderiv ℝ (squareCutoff ρ d) z‖) :=
    radius_continuous.mul ((squareCutoff_C1 hc d).continuous_fderiv one_ne_zero).norm
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Point) d).exists_bound_of_continuousOn
    hc'.continuousOn
  refine ⟨|B|,fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ d
  · have hm : z ∈ Metric.closedBall (0 : Point) d := by
      rwa [Metric.mem_closedBall,dist_zero_right]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans ((hB z hm).trans (le_abs_self _)))
  · have he : squareCutoff ρ d =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually
        (lt_mem_nhds (lt_of_not_ge hz))] with y hy
      have hv (v : ℝ) (h : d < ‖v‖) : ρ (v/d) = 0 := by
        refine hs _ ?_
        rw [abs_div,abs_of_pos hd,le_div_iff₀ hd,one_mul]
        exact h.le
      rw [Prod.norm_def] at hy
      rcases lt_max_iff.mp hy with h | h
      · rw [squareCutoff,hv _ h,zero_mul]
      · rw [squareCutoff,hv _ h,mul_zero]
    rw [he.fderiv_eq]
    simp

theorem Admissible.full_principal (A : Admissible e I p Z)
    (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (hn : Normalized e p) (ht : t ∈ I) (hm : 0 ≤ M) (hM : HorizontalBound I e Z t M)
    (ha : 1 < α) (hb : α < 2) (x : Point) :
    IsPrincipalValue (GraphKernel.potential α (GraphKernel.greenConstant α))
      (slice (W p lam Z) t) x := by
  refine A.principal_value (χ := 1) (B := 0) hi hl hn (full_kernel ha hb _) ht hm hM
    ha hb ?_ contDiff_const (fun _ => rfl) (fun _ => by simp) (fun _ => by simp) x
  rw [one_mul]
  exact funext fun z => (Principal.green_eq_potential ha hb z).symm

theorem Admissible.cutoff_principal (A : Admissible e I p Z)
    (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I)
    (hn : Normalized e p) (ht : t ∈ I) (hm : 0 ≤ M) (hM : HorizontalBound I e Z t M)
    (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hc : ContDiff ℝ 1 ρ) (he : Function.Even ρ) (hρ : ∀ v, |ρ v| ≤ 1)
    (hs : ∀ v, 1 ≤ |v| → ρ v = 0) (x : Point) :
    IsPrincipalValue (GraphKernel.cutoff ρ d α (GraphKernel.greenConstant α))
      (slice (W p lam Z) t) x := by
  obtain ⟨B,hB⟩ := squareCutoff_bound hc hs hd
  refine A.principal_value hi hl hn (cutoff_kernel ha hb hc.continuous.measurable hρ d _)
    ht hm hM ha hb ?_ (squareCutoff_C1 hc d) ?_ ?_ hB x
  · funext z
    simp only [Function.uncurry,GraphKernel.cutoff,Pi.mul_apply,squareCutoff,
      Principal.green_eq_potential ha hb]
  · intro z
    simp only [squareCutoff,Prod.fst_neg,Prod.snd_neg,neg_div,he _]
  · intro z
    rw [squareCutoff,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hρ _)).trans (hρ _)

end GsqgSingular.GraphLevel
