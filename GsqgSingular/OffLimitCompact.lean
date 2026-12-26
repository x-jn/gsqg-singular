/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OffLimitSpec
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Sequences

@[expose] public section

/-! # Limits of spatial derivatives on an open convex set -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace GsqgSingular.OffCenter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set Point} {g : Point → E} {x y : Point} {B : ℝ}
  {ι : Type*} {l : Filter ι} {G : ι → Point → E}

/-- A single quadratic remainder bound works on an open convex set. -/
theorem remainder_on (ho : IsOpen U) (hc : Convex ℝ U)
    (hg : ContDiffOn ℝ ∞ g U)
    (hb : ∀ z ∈ U, ‖iteratedFDeriv ℝ 2 g z‖ ≤ B) (hx : x ∈ U) (hy : y ∈ U) :
    ‖g y - g x - fderiv ℝ g x (y-x)‖ ≤ |B| * ‖y-x‖ * ‖y-x‖ := by
  have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hg).2
  have h₂ (z : Point) (hz : z ∈ U) : ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ |B| := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (hb z hz).trans (le_abs_self _)
  have hdiff (z : Point) (hz : z ∈ U) : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hd.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  let r := ‖y-x‖
  have hs := hc.inter (convex_closedBall x r)
  have h₁ (z : Point) (hz : z ∈ U ∩ closedBall x r) :
      ‖fderiv ℝ g z - fderiv ℝ g x‖ ≤ |B| * r := by
    have hzr := mem_closedBall.mp hz.2
    rw [dist_eq_norm] at hzr
    exact (hc.norm_image_sub_le_of_norm_fderiv_le hdiff h₂ hx hz.1).trans
      (mul_le_mul_of_nonneg_left hzr (abs_nonneg _))
  exact hs.norm_image_sub_le_of_norm_fderiv_le'
    (fun z (hz : z ∈ U ∩ closedBall x r) =>
      (hg.contDiffAt (ho.mem_nhds hz.1)).differentiableAt (by simp))
    h₁ ⟨hx,mem_closedBall_self (norm_nonneg _)⟩ ⟨hy,by rw [mem_closedBall,dist_eq_norm]⟩

/-- Passing to the limit in the remainder proves the derivative without
any assumption that the limiting function is differentiable. -/
theorem hasFDerivAt_of_cluster [NeBot l] (ho : IsOpen U) (hc : Convex ℝ U)
    (hG : ∀ᶠ i in l, ContDiffOn ℝ ∞ (G i) U)
    (hb : ∀ᶠ i in l, ∀ z ∈ U, ‖iteratedFDeriv ℝ 2 (G i) z‖ ≤ B)
    (hp : ∀ z ∈ U, Tendsto (fun i => G i z) l (𝓝 (g z)))
    (hx : x ∈ U) {A : Point →L[ℝ] E}
    (hA : Tendsto (fun i => fderiv ℝ (G i) x) l (𝓝 A)) :
    HasFDerivAt g A x := by
  have h₀ (z : Point) (hz : z ∈ U) :
      ‖g z - g x - A (z-x)‖ ≤ |B| * ‖z-x‖ * ‖z-x‖ := by
    have he : Continuous (fun L : Point →L[ℝ] E => L (z-x)) :=
      continuous_id.clm_apply continuous_const
    refine le_of_tendsto (((hp z hz).sub (hp x hx)).sub ((he.tendsto A).comp hA)).norm ?_
    filter_upwards [hG,hb] with i hi hbi
    exact remainder_on ho hc hi hbi hx hz
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc' => ?_)
  have ht : Tendsto (fun z : Point => |B| * ‖z-x‖) (𝓝 x) (𝓝 0) := by
    simpa using (((tendsto_id (α := Point) (x := 𝓝 x)).sub_const x).norm.const_mul |B|)
  filter_upwards [ho.mem_nhds hx,ht.eventually (gt_mem_nhds hc')] with z hz h
  exact (h₀ z hz).trans (mul_le_mul_of_nonneg_right (le_of_lt h) (norm_nonneg _))

variable [FiniteDimensional ℝ E] [NeBot l] [l.IsCountablyGenerated]

/-- In finite dimension the first-order bound gives a convergent
subsequence at one point. The uniform second-order bound identifies
every cluster point, so we get convergence on the original filter. -/
theorem first_limit (ho : IsOpen U) (hc : Convex ℝ U)
    (hG : ∀ᶠ i in l, ContDiffOn ℝ ∞ (G i) U)
    {A : ℝ} (ha : ∀ᶠ i in l, ∀ z ∈ U, ‖iteratedFDeriv ℝ 1 (G i) z‖ ≤ A)
    (hb : ∀ᶠ i in l, ∀ z ∈ U, ‖iteratedFDeriv ℝ 2 (G i) z‖ ≤ B)
    (hp : ∀ z ∈ U, Tendsto (fun i => G i z) l (𝓝 (g z))) (hx : x ∈ U) :
    DifferentiableAt ℝ g x ∧
      Tendsto (fun i => fderiv ℝ (G i) x) l (𝓝 (fderiv ℝ g x)) := by
  have hsub (a : ℕ → ι) (h : Tendsto a atTop l) :
      ∃ (b : ℕ → ℕ) (L : Point →L[ℝ] E), HasFDerivAt g L x ∧
        Tendsto (fun n => fderiv ℝ (G (a (b n))) x) atTop (𝓝 L) := by
    have hball : ∀ᶠ n in atTop, fderiv ℝ (G (a n)) x ∈ closedBall (0 : Point →L[ℝ] E) A := by
      filter_upwards [h.eventually ha] with n hn
      rw [mem_closedBall,dist_zero_right,← norm_iteratedFDeriv_one]
      exact hn x hx
    obtain ⟨L,_,b,hb',hb₁⟩ := (isCompact_closedBall (0 : Point →L[ℝ] E) A).tendsto_subseq'
      (x := fun n => fderiv ℝ (G (a n)) x) hball.frequently
    have hcomp := h.comp hb'.tendsto_atTop
    refine ⟨b,L,?_,hb₁⟩
    exact hasFDerivAt_of_cluster (G := G ∘ a ∘ b) ho hc (hcomp.eventually hG)
      (hcomp.eventually hb) (fun z hz => (hp z hz).comp hcomp) hx hb₁
  constructor
  · obtain ⟨a,ha'⟩ := exists_seq_tendsto l
    obtain ⟨_,_,hd,_⟩ := hsub a ha'
    exact hd.differentiableAt
  · apply tendsto_of_subseq_tendsto
    intro a h
    obtain ⟨b,L,hd,ht⟩ := hsub a h
    rw [hd.fderiv]
    exact ⟨b,ht⟩

end GsqgSingular.OffCenter
