/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OffLimitPair
public import GsqgSingular.StripLimitCritical
public import GsqgSingular.Quotient
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-! # Exact regularity sets of the two terminal fields -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace GsqgSingular.OffCenter

open scoped NNReal

variable {T α : ℝ} {v : Velocity} {f : Path} {z : Field}

/-- A single derivative of the gradient at the origin would already
give the one-point critical estimate. -/
theorem critical_of_differentiable (ha : 1 < α) (hu : α ≤ 2)
    (h : DifferentiableAt ℝ (fderiv ℝ z) 0) : StripLimit.CriticalAtZero α z := by
  obtain ⟨K,hK,hb⟩ := h.isBigO_sub.exists_pos
  obtain ⟨r,hr,hm⟩ := Metric.mem_nhds_iff.mp hb.bound
  refine ⟨K,hK,min r 1,lt_min hr zero_lt_one,?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  have hle : ‖fderiv ℝ z x - fderiv ℝ z 0‖ ≤ K * ‖x‖ := by
    simpa only [Set.mem_ofPred_eq,sub_zero] using
      hm (show x ∈ ball (0 : Point) r by rwa [mem_ball,dist_zero_right])
  apply hle.trans
  apply mul_le_mul_of_nonneg_left _ hK.le
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
    (norm_nonneg x) h₂.le (sub_nonneg.mpr ha.le) (show α - 1 ≤ 1 by linarith)

/-- For a periodic scalar trace failing the critical estimate, the
gradient is differentiable exactly away from the translates of zero. -/
theorem SpatiallySmooth.gradient_iff (hf : SpatiallySmooth T f)
    (hT : 0 ≤ T) (ha : 1 < α) (hu : α ≤ 2) (hp : Periodic (f T))
    (hc : ¬ StripLimit.CriticalAtZero α (f T)) (x : Point) :
    DifferentiableAt ℝ (fderiv ℝ (f T)) x ↔ x ∉ range lattice := by
  constructor
  · rintro hd ⟨k,rfl⟩
    apply hc
    apply critical_of_differentiable ha hu
    let τ : Point → Point := fun y => y + lattice k
    have ht : DifferentiableAt ℝ τ 0 := differentiableAt_id.add_const _
    have hd' : DifferentiableAt ℝ (fderiv ℝ (f T)) (τ 0) := by simpa [τ] using hd
    have eq : (fderiv ℝ (f T)) ∘ τ = fderiv ℝ (f T) :=
      funext fun y => Quotient.periodic_fderiv hp y k
    have hf' := hd'.comp (0 : Point) ht
    rwa [eq] at hf'
  · intro hx
    exact ((hf.1 T (right_mem_Icc.mpr hT) x hx).fderiv_right
      (m := ∞) (by simp)).differentiableAt (by simp)

theorem SpatiallySmooth.twice_iff (hf : SpatiallySmooth T f)
    (hT : 0 ≤ T) (ha : 1 < α) (hu : α ≤ 2) (hp : Periodic (f T))
    (hc : ¬ StripLimit.CriticalAtZero α (f T)) (x : Point) :
    ContDiffAt ℝ 2 (f T) x ↔ x ∉ range lattice := by
  refine ⟨fun hx => (hf.gradient_iff hT ha hu hp hc x).mp ?_,
    fun hx => (hf.1 T (right_mem_Icc.mpr hT) x hx).of_le (by simp)⟩
  exact (hx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)

theorem SpatiallySmooth.terminal_iff (hf : SpatiallySmooth T f)
    (hT : 0 ≤ T) (ha : 1 < α) (hu : α ≤ 2) (hp : Periodic (f T))
    (hc : ¬ StripLimit.CriticalAtZero α (f T)) (x : Point) :
    ContDiffAt ℝ ∞ (f T) x ↔ x ∉ range lattice :=
  ⟨fun hx => (hf.twice_iff hT ha hu hp hc x).mp (hx.of_le (by simp)),
    hf.1 T (right_mem_Icc.mpr hT) x⟩

/-- Local Lipschitz regularity of the terminal velocity has the same
regular set as smoothness. -/
theorem VectorSmooth.lipschitz_iff (hv : VectorSmooth T v)
    (hT : 0 ≤ T) (hp : Periodic (v T))
    (hn : ∀ W ∈ 𝓝 (0 : Point), ∀ L : ℝ≥0, ¬ LipschitzOnWith L (v T) W) (x : Point) :
    (∃ L : ℝ≥0, ∃ W ∈ 𝓝 x, LipschitzOnWith L (v T) W) ↔ x ∉ range lattice := by
  constructor
  · rintro ⟨L,W,hW,hL⟩ ⟨k,rfl⟩
    let τ : Point → Point := fun y => y + lattice k
    have ht : Continuous τ := continuous_id.add continuous_const
    have hw : τ ⁻¹' W ∈ 𝓝 (0 : Point) :=
      ht.continuousAt.preimage_mem_nhds (by simpa [τ] using hW)
    apply hn _ hw L
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy w hw'
    have h := hL.dist_le_mul (τ y) hy (τ w) hw'
    simpa only [τ,hp _ k,dist_add_right] using h
  · intro hx
    exact ((hv.1 T (right_mem_Icc.mpr hT) x hx).of_le
      (show (1 : ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith

theorem VectorSmooth.once_iff (hv : VectorSmooth T v)
    (hT : 0 ≤ T) (hp : Periodic (v T))
    (hn : ∀ W ∈ 𝓝 (0 : Point), ∀ L : ℝ≥0, ¬ LipschitzOnWith L (v T) W) (x : Point) :
    ContDiffAt ℝ 1 (v T) x ↔ x ∉ range lattice :=
  ⟨fun hx => (hv.lipschitz_iff hT hp hn x).mp hx.exists_lipschitzOnWith,
    fun hx => (hv.1 T (right_mem_Icc.mpr hT) x hx).of_le (by simp)⟩

theorem VectorSmooth.terminal_iff (hv : VectorSmooth T v)
    (hT : 0 ≤ T) (hp : Periodic (v T))
    (hn : ∀ W ∈ 𝓝 (0 : Point), ∀ L : ℝ≥0, ¬ LipschitzOnWith L (v T) W) (x : Point) :
    ContDiffAt ℝ ∞ (v T) x ↔ x ∉ range lattice :=
  ⟨fun hx => (hv.once_iff hT hp hn x).mp (hx.of_le (by simp)),
    hv.1 T (right_mem_Icc.mpr hT) x⟩

end GsqgSingular.OffCenter
