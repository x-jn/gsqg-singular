/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelTransfer
public import GsqgSingular.GraphLevelLipschitz
public import GsqgSingular.RieszCutoff

@[expose] public section

/-!
# Comparing the true periodic potential with the infinite-strip operator

On the central horizontal period the difference is the smooth correction
to the planar Green function. Outside that period it is the negative of
the planar kernel. Both regions share one integrable majorant.
-/

noncomputable section

namespace GsqgSingular.GraphLevel

open Set Filter MeasureTheory
open scoped ContDiff Real Topology

variable {α L δ e t m r v : ℝ} {φ : ℝ → ℝ} {I : Set ℝ} {Z Z' : Event → ℝ}

/-- Horizontal cropping is part of the restriction theorem. -/
def periodError (α L δ : ℝ) : ℝ → ℝ → ℝ :=
  onPeriod L (periodicKernel α δ) - Riesz.G α

def errorSize (α : ℝ) :=
  Riesz.errorConstant α * (2*π)^α + 4 * GraphKernel.greenConstant α

def errorRatio (L : ℝ) := (32*π + 4) / (L/2)

theorem errorSize_nonneg (ha : 1 < α) (hb : α < 2) : 0 ≤ errorSize α := by
  have hc := GraphKernel.greenConstant_pos ha hb
  have hC := Riesz.correctionConstant_nonneg ha hb
  unfold errorSize Riesz.errorConstant
  positivity

theorem errorRatio_pos (hL : 0 < L) : 0 < errorRatio L := by
  unfold errorRatio
  positivity

theorem periodError_strip (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (L : ℝ) :
    StripKernel (periodError α L δ) :=
  ((torus_kernel ha hb).scaled_strip L (δ^α) hδ).sub (full_kernel ha hb _)

theorem periodError_inside (α δ : ℝ) (hr : |r| ≤ L/2) :
    periodError α L δ r = Riesz.cutError α L δ (fun _ => 1) r := by
  have hx : r ∈ periodInterval L := abs_le.mp hr
  funext v
  simp [periodError,onPeriod,periodicKernel,scaledKernel,hx,Riesz.cutError,
    GraphKernel.cutoff,Riesz.G]

theorem periodError_outside (α δ : ℝ) (hr : L/2 < |r|) :
    periodError α L δ r = -Riesz.G α r := by
  have hx : r ∉ periodInterval L := fun h => hr.not_ge (abs_le.mpr h)
  funext v
  simp [periodError,onPeriod,hx]

private theorem tail_scale (ha : 1 < α) (hL : 0 < L)
    {b u x : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hb' : b ≤ errorSize α) (hu' : u ≤ 32*π + 4)
    (hx : max (L/2) ‖r‖ ≤ x) (n : ℕ) :
    b * u^n * n.factorial * x^(-α-(n:ℝ)) ≤
      errorSize α * errorRatio L ^ n * n.factorial * GraphKernel.tail α (L/2) r := by
  have ht : 0 < L/2 := half_pos hL
  have ht' := ht.trans_le (le_max_left (L/2) ‖r‖)
  have hpow := Real.rpow_le_rpow_of_nonpos ht' hx (show -α ≤ 0 by linarith)
  have hl := (le_max_left _ _).trans hx
  have hC := hb.trans hb'
  have hxp := ht'.trans_le hx
  rw [Real.rpow_sub (ht'.trans_le hx), Real.rpow_natCast]
  calc
    _ ≤ errorSize α * (32*π + 4)^n * n.factorial *
        ((max (L/2) ‖r‖)^(-α) / (L/2)^n) := by gcongr
    _ = _ := by
      unfold errorRatio GraphKernel.tail
      simp only [div_pow]
      ring

/-- Uniform comparison of the vertical Taylor coefficients, including
the full exterior tail. Each derivative gains another power of 1/L. -/
theorem periodError_bound (ha : 1 < α) (hb : α < 2)
    (hδ : 0 < δ) (hL : 64 < L) (hs : δ*L = 2*π) (r : ℝ) (hv : |v| ≤ 4) (n : ℕ) :
    |iteratedDeriv n (periodError α L δ r) v| ≤
      errorSize α * errorRatio L ^ n * n.factorial * GraphKernel.tail α (L/2) r := by
  have h₀ : 0 < L := by linarith
  have hc := GraphKernel.greenConstant_pos ha hb
  have hC : 0 ≤ Riesz.errorConstant α := by
    have h := Riesz.correctionConstant_nonneg ha hb
    unfold Riesz.errorConstant
    positivity
  rcases le_or_gt |r| (L/2) with hr | hr
  · rw [periodError_inside α δ hr]
    have hk := Riesz.cutError_bound (ρ := fun _ => 1) ha hb hδ hL hs
      (fun _ _ => rfl) (fun _ => by simp) hr hv n
    exact hk.trans (tail_scale ha h₀ (by positivity) (by positivity)
      (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by norm_num))
      (max_le (by linarith) ((Real.norm_eq_abs _).trans_le (by linarith))) n)
  · rw [periodError_outside α δ hr,iteratedDeriv_neg,abs_neg]
    have hr₀ : r ≠ 0 := abs_pos.mp (by linarith)
    have hk := GraphKernel.vertical_bound n (zero_lt_one.trans ha) hb hc.le
      (GraphKernel.off_axis hr₀ v)
    rw [mul_right_comm (4 * GraphKernel.greenConstant α)] at hk
    have hR : ‖r‖ ≤ PV.radius (r,v) := (Real.norm_eq_abs r).trans_le
      (GraphKernel.abs_first_le_radius _ _)
    exact hk.trans (tail_scale ha h₀ (by positivity) (by norm_num)
      (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_left (by positivity))
      (max_le (hr.le.trans (GraphKernel.abs_first_le_radius r v)) hR) n)

theorem periodError_hasDerivAt (ha : 1 < α) (hb : α < 2)
    (hδ : 0 < δ) (hL : 64 < L) (hs : δ*L = 2*π) (r : ℝ) (hv : |v| ≤ 4) (n : ℕ) :
    HasDerivAt (iteratedDeriv n (periodError α L δ r))
      (iteratedDeriv (n+1) (periodError α L δ r) v) v := by
  rcases le_or_gt |r| (L/2) with hr | hr
  · rw [periodError_inside α δ hr]
    exact Riesz.cutError_hasDerivAt ha hb hδ (by linarith) hs (fun _ _ => rfl) hr
      (by linarith) n
  · have hr₀ : r ≠ 0 := abs_pos.mp (by linarith)
    rw [periodError_outside α δ hr,iteratedDeriv_succ]
    apply DifferentiableAt.hasDerivAt
    rw [show iteratedDeriv n (-Riesz.G α r) = -(iteratedDeriv n (Riesz.G α r)) from
      funext (iteratedDeriv_neg n _)]
    exact (GraphKernel.potential_iterated_differentiable α (GraphKernel.greenConstant α)
      n (GraphKernel.off_axis hr₀ v)).neg

def lossConstant (α : ℝ) := 4 * (errorSize α *
  (2 * (1 + 1 / (α-1)) / 2^(1-α)))

theorem lossConstant_nonneg (ha : 1 < α) (hb : α < 2) : 0 ≤ lossConstant α := by
  have hc := errorSize_nonneg ha hb
  have hp := sub_pos.mpr ha
  unfold lossConstant
  positivity

/-- A pointwise version of (nl:perdiff) before deleting any output
frequency. No constants depend on the horizontal graph scale. -/
theorem periodic_loss (ha : 1 < α) (hb : α < 2)
    (hδ : 0 < δ) (hL : 64 < L) (hs : δ*L = 2*π)
    (h : Band.Bump e φ) (A : Admissible e I (signedDensity φ) Z)
    (A' : Admissible e I (signedDensity φ) Z') (hi : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (hd : ∀ x, ∀ y ∈ bands e, |Z ((t,x),y) - Z' ((t,x),y)| ≤ m)
    (l : ℝ) (X : ℝ) {y : ℝ} (hy : y ∈ bands e) :
    let D (K : ℝ → ℝ → ℝ) (f : Event → ℝ) :=
      graphPotential K l (signedDensity φ) (slice f t) (l*X,y)
    let K := onPeriod L (periodicKernel α δ)
    |(D K Z - D (Riesz.G α) Z) - (D K Z' - D (Riesz.G α) Z')| ≤
      lossConstant α * L^(1-α) * m := by
  intro D K
  have h₀ : 0 < L := by linarith
  have hK : StripKernel K := (torus_kernel ha hb).scaled_strip L (δ^α) hδ
  have hG : StripKernel (Riesz.G α) := full_kernel ha hb _
  have hn := normalized h A.narrow
  have hl : ContDiffOn ℝ 1 (fun _ => l) I := contDiffOn_const
  have ht' := GraphKernel.tail_mass ha (half_pos h₀)
  let T (r : ℝ) := errorSize α * GraphKernel.tail α (L/2) r
  have hT : Integrable T := ht'.1.const_mul _
  have hB (r u : ℝ) (hu : |u| ≤ 4) : |periodError α L δ r u| ≤ T r := by
    simpa only [T,iteratedDeriv_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one] using
      periodError_bound ha hb hδ hL hs r hu 0
  unfold D
  rw [← A.graph_sub hi hl hn hK hG ht X hy,← A'.graph_sub hi hl hn hK hG ht X hy]
  refine (graph_lipschitz A A' hi ht (periodError_strip ha hb hδ L)
    hT hB hd l (z := (l*X,y)) hy).trans_eq ?_
  unfold T
  rw [signedDensity_mass h A.narrow,integral_const_mul,ht'.2,GraphKernel.tailMass,
    Real.div_rpow h₀.le (by norm_num : (0:ℝ) ≤ 2)]
  unfold lossConstant
  ring

end GsqgSingular.GraphLevel
