/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.HyperplaneClock
public import GsqgSingular.PropagatorMoving

@[expose] public section

/-!
# Recovery of the initial clock from the extended shear

The common lower bound on the shear drop fixes the length of the
constant extension. Uniform perturbations of size e move its right
endpoint by at most twice e divided by the drop rate.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter Set Propagator Hyperplane
open scoped Topology

variable {s t a δ e : ℝ}

theorem start_estimate (U : Schedule s 0 δ) (V : Schedule t 0 δ)
    (hs : s ∈ Icc a (0:ℝ)) (ht : t ∈ Icc a (0:ℝ))
    (h : ∀ r ∈ Icc a (0:ℝ), dist (extendLeft s U.shear r) (extendLeft t V.shear r) ≤ e) :
    δ * dist s t ≤ 2*e := by
  have hu := h s hs
  have hv := h t ht
  rw [Real.dist_eq,extendLeft,extendLeft,max_self] at hu hv
  rw [Real.dist_eq]
  rcases le_total s t with hst|hst
  · rw [max_eq_left hst,abs_le] at hu
    rw [max_eq_right hst,abs_le] at hv
    rw [abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith only [U.drop s (left_mem_Icc.mpr hs.2) t ⟨hst,ht.2⟩ hst,hu.2,hv.1]
  · rw [max_eq_right hst,abs_le] at hu
    rw [max_eq_left hst,abs_le] at hv
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    linarith only [V.drop t (left_mem_Icc.mpr ht.2) s ⟨hst,hs.2⟩ hst,hu.2,hv.1]

theorem continuous_start {F : Type*} [TopologicalSpace F]
    {u : F → ℝ} (D : ∀ x, Schedule (u x) 0 δ)
    (hδ : 0 < δ) (hu : ∀ x, u x ∈ Icc a (0:ℝ))
    (h : ∀ x, TendstoUniformlyOn (fun y => extendLeft (u y) (D y).shear)
      (extendLeft (u x) (D x).shear) (𝓝 x) (Icc a 0)) :
    Continuous u := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h x) (δ*ε/4) (by positivity)] with y hy
  have hh := start_estimate (D x) (D y) (hu x) (hu y) (e := δ*ε/4)
    (fun t ht => (hy t ht).le)
  rw [dist_comm]
  apply (mul_lt_mul_iff_right₀ hδ).mp
  linarith only [hh,mul_pos hδ hε]

end GsqgSingular.PacketBudget
