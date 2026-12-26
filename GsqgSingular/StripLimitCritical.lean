/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitClosed
public import GsqgSingular.PVCommutator
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-!
# Failure of the critical Hölder modulus at the terminal maximum

A deficit at the last level alone need not leave a trace at T. A fixed
earlier level has a strictly positive amplitude floor as the truncation
tends to infinity. This allows one to choose a scale first, then take
the uniform limit at that scale.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace GsqgSingular.StripLimit
open SmoothStability SmoothLimit

variable {α T c R d : ℝ} {z : Field} {ρ : ℕ → Field} {φ : ℕ → ℕ}
variable {a : Amplitude} {q : Profile} {θ : ℕ → Path}

/-- There are arbitrarily large scaled deficits in arbitrarily small
neighbourhoods. The positive floor η can depend on both thresholds,
and is uniform only in the subsequent truncation level. -/
def PersistentDrops (α c R : ℝ) (ρ : ℕ → Field) : Prop :=
  ∀ K : ℝ, 0 < K → ∀ r : ℝ, 0 < r → ∃ η > 0, ∀ᶠ n in atTop,
    ∃ a δ : ℝ, η ≤ a ∧ 0 < δ ∧ R * δ < r ∧ K * δ ^ α ≤ a ∧
      Terminal.AreaDrop (ρ n) a δ c R

/-- A one-point estimate on the derivative, weaker than membership in
C^{1,α-1} in any neighbourhood of the origin. -/
def CriticalAtZero (α : ℝ) (z : Field) : Prop :=
  ∃ K > 0, ∃ r > 0, ∀ x : Point, ‖x‖ < r →
    ‖fderiv ℝ z x - fderiv ℝ z 0‖ ≤ K * ‖x‖ ^ (α - 1)

theorem Expansion.component_drop (he : Expansion T a q θ) (hT : 0 ≤ T)
    {n i : ℕ} (hi : i ≤ n)
    (ha : ∀ j ≤ n, 0 ≤ a n j) (hq : ∀ j ≤ n, ∀ x, q n j T x ≤ q n j T 0)
    {δ : ℝ} (hd : Terminal.AreaDrop (q n i T) 1 δ c R) :
    Terminal.AreaDrop (θ n T) (a n i) δ c R := by
  let b : Fin (n+1) → ℝ := fun j => a n j
  let p : Fin (n+1) → Field := fun j => q n j T
  have hs (x : Point) : HasSum (fun j => b j * p j x) (θ n T x + 0) := by
    rw [add_zero, he.2 n T (right_mem_Icc.mpr hT) x,
      ← Fin.sum_univ_eq_sum_range (fun j => a n j * q n j T x)]
    exact hasSum_fintype _
  obtain ⟨_, A, hA, harea, hdrop⟩ := hd
  exact Terminal.areaDrop_of_sum hs (fun j => ha j (Nat.le_of_lt_succ j.isLt))
    (fun j => hq j (Nat.le_of_lt_succ j.isLt)) ⟨i,Nat.lt_succ_of_le hi⟩ hA harea
    (fun x hx => (hdrop x hx).1) (fun x hx => (hdrop x hx).2)

theorem PersistentDrops.maximum (h : PersistentDrops α c R ρ)
    (hφ : StrictMono φ)
    (hz : TendstoUniformly (fun n x => ρ (φ n) x - d) z atTop) (x : Point) :
    z x ≤ z 0 := by
  obtain ⟨_, _, he⟩ := h 1 zero_lt_one 1 zero_lt_one
  refine le_of_tendsto_of_tendsto (hz.tendsto_at x) (hz.tendsto_at 0) ?_
  filter_upwards [hφ.tendsto_atTop.eventually he] with n hn
  obtain ⟨_, _, _, _, _, _, hd⟩ := hn
  exact sub_le_sub (hd.1 x) le_rfl

theorem PersistentDrops.unbounded (h : PersistentDrops α c R ρ)
    (hα : 0 < α) (hc : 0 < c) (hR : 0 < R) (hφ : StrictMono φ)
    (hz : TendstoUniformly (fun n x => ρ (φ n) x - d) z atTop)
    {K r : ℝ} (hK : 0 < K) (hr : 0 < r) :
    ∃ x : Point, ‖x‖ < r ∧ K * ‖x‖ ^ α < z 0 - z x := by
  obtain ⟨η, hη, hp⟩ := h (8 * K * R ^ α) (by positivity) r hr
  obtain ⟨n, hn, hu⟩ := ((hφ.tendsto_atTop.eventually hp).and
    (Metric.tendstoUniformly_iff.mp hz (η/8) (by positivity))).exists
  obtain ⟨a, δ, ha, hδ, hsmall, hlarge, _, A, _, harea, hd⟩ := hn
  have hA : A.Nonempty := by
    by_contra hA
    have he : A = ∅ := not_nonempty_iff_eq_empty.mp hA
    have hv := (show 0 < c * δ ^ 2 by positivity).trans_le harea
    simp [he] at hv
  obtain ⟨x, hx⟩ := hA
  have hx' := (PV.norm_le_radius x).trans (hd x hx).1
  refine ⟨x, hx'.trans_lt hsmall, ?_⟩
  have hg := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hx' hα.le) hK.le
  rw [Real.mul_rpow hR.le hδ.le] at hg
  have h₀ : |z 0 - (ρ (φ n) 0 - d)| < η / 8 := by
    simpa only [Real.dist_eq] using hu 0
  have h₁ : |z x - (ρ (φ n) x - d)| < η / 8 := by
    simpa only [Real.dist_eq] using hu x
  linarith only [hg, (abs_lt.mp h₀).1, (abs_lt.mp h₁).2, (hd x hx).2, hlarge, ha, hη]

/-- This failure concerns the limiting field at T, not a sequence of
norms along varying approximants. -/
theorem PersistentDrops.not_critical (h : PersistentDrops α c R ρ)
    (hα : 1 < α) (hc : 0 < c) (hR : 0 < R) (hφ : StrictMono φ)
    (hz : TendstoUniformly (fun n x => ρ (φ n) x - d) z atTop)
    (hf : ContDiff ℝ 1 z) : ¬ CriticalAtZero α z := by
  rintro ⟨K, hK, r, hr, hmod⟩
  have hm : IsLocalMax z 0 := Eventually.of_forall (h.maximum hφ hz)
  have hd := hm.fderiv_eq_zero
  obtain ⟨x, hx, hg⟩ := h.unbounded (zero_lt_one.trans hα) hc hR hφ hz hK hr
  have hx₀ : x ≠ 0 := by
    intro he
    have hp := mul_nonneg hK.le (Real.rpow_nonneg (norm_nonneg x) α)
    have := hp.trans_lt hg
    simp [he] at this
  have hbound (y : Point) (hy : y ∈ Metric.closedBall (0 : Point) ‖x‖) :
      ‖fderiv ℝ z y‖ ≤ K * ‖x‖ ^ (α - 1) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have h' := hmod y (hy.trans_lt hx)
    rw [hd, sub_zero] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg y) hy (sub_nonneg.mpr hα.le)) hK.le)
  have hle := (convex_closedBall (0 : Point) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hf.differentiable (by simp) y) hbound
    (show x ∈ Metric.closedBall (0 : Point) ‖x‖ by simp)
    (Metric.mem_closedBall_self (norm_nonneg _))
  rw [Real.norm_eq_abs, zero_sub, norm_neg, mul_assoc,
    ← Real.rpow_add_one (norm_pos_iff.mpr hx₀).ne', sub_add_cancel] at hle
  exact hg.not_ge ((le_abs_self _).trans hle)

end GsqgSingular.StripLimit
