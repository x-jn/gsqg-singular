/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.PVCommutator
public import GsqgSingular.EarlyProfileDefs

@[expose] public section

/-!
# The two early kernels

The inner radial cutoff acts on the stream function, including the annular
term in its gradient. The outer cutoff is exactly the square mask of
PV.Convolution. Distances in support statements use the product norm,
while the singular estimates use the Euclidean radius.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff Topology

namespace GsqgSingular.EarlyKernel

open PV PV.Convolution Synthesis

variable {α d ε : ℝ} {z : Point}

def ψ (z : Point) : ℝ := Real.smoothTransition ((4 * sqLen z - 1) / 3)

def dilate (a : ℝ) : Point →L[ℝ] Point := a⁻¹ • ContinuousLinearMap.id ℝ Point

def inner (ε : ℝ) : Field := ψ ∘ dilate ε

def outer (d : ℝ) : Field := mask d (.id ℝ Point)

def cut (d ε : ℝ) : Field := inner ε * outer d

def stream (α d ε : ℝ) : Field := cut d ε * green α

/-- The ordinary, smooth kernel of (ep:transport). -/
def kc (α d ε : ℝ) : Point → Point := rotatedGradient (stream α d ε)

/-- The true compact-square principal value operator in (ep:pv). -/
def Kd (α d : ℝ) : Field → Point → Point := squareVelocity α d (.id ℝ Point)

def kcComp (α d ε : ℝ) (i : Bool) : Field := fun z => component i (kc α d ε z)

def kdComp (α d : ℝ) (i : Bool) : Field := scaled α 1 (outer d) i

theorem ψ_smooth : ContDiff ℝ ∞ ψ := by
  unfold ψ sqLen
  fun_prop

theorem ψ_mem (z : Point) : ψ z ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem ψ_radial (z w : Point) (h : radius z = radius w) : ψ z = ψ w := by
  have hs (x : Point) : radius x ^ 2 = sqLen x :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [ψ, ψ, ← hs z, ← hs w, h]

theorem ψ_zero (h : radius z ≤ 1/2) : ψ z = 0 := by
  have hs : radius z ^ 2 = sqLen z :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  apply Real.smoothTransition.zero_of_nonpos
  linarith [pow_le_pow_left₀ (radius_nonneg z) h 2]

theorem ψ_one (h : 1 ≤ radius z) : ψ z = 1 := by
  have hs : radius z ^ 2 = sqLen z :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  apply Real.smoothTransition.one_of_one_le
  linarith [pow_le_pow_left₀ zero_le_one h 2]

theorem radius_dilate (hε : 0 < ε) (z : Point) :
    radius (dilate ε z) = ε⁻¹ * radius z := by
  change radius (ε⁻¹ • z) = _
  rw [radius_smul, abs_of_pos (inv_pos.mpr hε)]

theorem inner_zero (hε : 0 < ε) (hz : radius z ≤ ε/2) : inner ε z = 0 := by
  apply ψ_zero
  rw [radius_dilate hε, inv_mul_le_iff₀ hε]
  linarith

theorem inner_one (hε : 0 < ε) (hz : ε ≤ radius z) : inner ε z = 1 := by
  apply ψ_one
  rw [radius_dilate hε, le_inv_mul_iff₀ hε, mul_one]
  exact hz

theorem outer_zero (hd : 0 < d) (hz : d ≤ ‖z‖) : outer d z = 0 := by
  have h : 1 ≤ ‖dilate d z‖ := by
    change 1 ≤ ‖d⁻¹ • z‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), le_inv_mul_iff₀ hd, mul_one]
    exact hz
  change taper (dilate d z).1 * taper (dilate d z).2 = 0
  rw [Prod.norm_def] at h
  rcases le_max_iff.mp h with h | h
  · rw [taper_zero h, zero_mul]
  · rw [taper_zero h, mul_zero]

theorem inner_smooth (ε : ℝ) : ContDiff ℝ ∞ (inner ε) :=
  ψ_smooth.comp (dilate ε).contDiff

theorem outer_smooth (d : ℝ) : ContDiff ℝ ∞ (outer d) :=
  square_smooth.comp (dilate d).contDiff

theorem cut_smooth (d ε : ℝ) : ContDiff ℝ ∞ (cut d ε) :=
  (inner_smooth ε).mul (outer_smooth d)

theorem outer_even (d : ℝ) (z : Point) : outer d (-z) = outer d z := by
  simp only [outer, mask, Function.comp_apply, map_neg, square_even]

theorem cut_even (d ε : ℝ) (z : Point) : cut d ε (-z) = cut d ε z := by
  simp only [cut, Pi.mul_apply, inner, Function.comp_apply, map_neg, outer_even]
  rw [ψ_radial _ _ (radius_neg _)]

theorem outer_le (d : ℝ) (z : Point) : |outer d z| ≤ 1 := square_le _

theorem cut_le (d ε : ℝ) (z : Point) : |cut d ε z| ≤ 1 := by
  rw [cut, Pi.mul_apply, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (outer_le d z)).trans
    ((abs_of_nonneg (ψ_mem _).1).trans_le (ψ_mem _).2)

theorem cut_zero_near (d : ℝ) (hε : 0 < ε) (hz : radius z < ε/2) :
    cut d ε =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [radius_continuous.continuousAt.eventually (gt_mem_nhds hz)] with y hy
  rw [cut, Pi.mul_apply, inner_zero hε hy.le, zero_mul]

theorem cut_eq_away (d : ℝ) (hε : 0 < ε) (hz : ε < radius z) :
    cut d ε =ᶠ[𝓝 z] outer d := by
  filter_upwards [radius_continuous.continuousAt.eventually (lt_mem_nhds hz)] with y hy
  rw [cut, Pi.mul_apply, inner_one hε hy.le, one_mul]

theorem outer_zero_away (hd : 0 < d) (hz : d < ‖z‖) :
    outer d =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with y hy
  exact outer_zero hd hy.le

theorem stream_smooth (α d : ℝ) (hε : 0 < ε) : ContDiff ℝ ∞ (stream α d ε) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : z = 0
  · subst z
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    have ht : radius 0 < ε/2 := by simpa [radius, sqLen] using half_pos hε
    filter_upwards [cut_zero_near d hε ht] with y hy
    rw [stream, Pi.mul_apply, hy, zero_mul]
  have hs : ContDiff ℝ ∞ sqLen := by unfold sqLen; fun_prop
  have hp : 0 < sqLen z := by
    rw [← show radius z ^ 2 = sqLen z from Real.sq_sqrt
      (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact sq_pos_of_pos ((norm_pos_iff.mpr hz).trans_le (norm_le_radius z))
  exact (cut_smooth d ε).contDiffAt.mul
    (contDiffAt_const.mul (hs.contDiffAt.rpow_const_of_ne hp.ne'))

theorem kc_smooth (α d : ℝ) (hε : 0 < ε) : ContDiff ℝ ∞ (kc α d ε) := by
  have hh := (stream_smooth α d hε).fderiv_right (m := ∞) (by simp)
  exact (hh.clm_apply contDiff_const).neg.prodMk (hh.clm_apply contDiff_const)

theorem kc_zero_near (α d : ℝ) (hε : 0 < ε) (hz : radius z < ε/2) :
    kc α d ε z = 0 := by
  have h : stream α d ε =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [cut_zero_near d hε hz] with y hy
    rw [stream, Pi.mul_apply, hy, zero_mul]
  simp [kc, rotatedGradient, h.fderiv_eq]

theorem kc_zero_away (α ε : ℝ) (hd : 0 < d) (hz : d < ‖z‖) :
    kc α d ε z = 0 := by
  have h : stream α d ε =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [outer_zero_away hd hz] with y hy
    rw [stream, cut, Pi.mul_apply, Pi.mul_apply, hy, mul_zero, zero_mul]
  simp [kc, rotatedGradient, h.fderiv_eq]

theorem kc_support (α ε : ℝ) (hd : 0 < d) (z : Point) (hz : kc α d ε z ≠ 0) :
    ‖z‖ ≤ d := le_of_not_gt fun h => hz (kc_zero_away α ε hd h)

theorem kc_compact (α ε : ℝ) (hd : 0 < d) : HasCompactSupport (kc α d ε) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Point) d)
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact kc_support α ε hd z hz

theorem kc_odd (α d : ℝ) (hε : 0 < ε) (z : Point) :
    kc α d ε (-z) = -kc α d ε z := by
  have he : stream α d ε ∘ (fun y : Point => -y) = stream α d ε := by
    funext y
    simp only [Function.comp_apply, stream, Pi.mul_apply, cut_even, green_eq, radius_neg]
  have ht := ((stream_smooth α d hε).differentiable (by simp) (-z)).hasFDerivAt.comp z
    (hasFDerivAt_id z).neg
  change HasFDerivAt (stream α d ε ∘ fun y : Point => -y) _ z at ht
  rw [he] at ht
  simp [kc, rotatedGradient, ht.fderiv]

theorem kc_divergence (α d : ℝ) (hε : 0 < ε) :
    FourierDeriv.divergence (kc α d ε) = 0 := by
  funext z
  have h := stream_smooth α d hε
  have h' := (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have he (i : Bool) (v : Point) :
      fderiv ℝ (kcComp α d ε i) z v =
        fderiv ℝ (fderiv ℝ (stream α d ε)) z v (direction i) := by
    have heq : kcComp α d ε i = fun x => fderiv ℝ (stream α d ε) x (direction i) := by
      funext x
      cases i
      · rw [show direction false = -((0,1) : Point) by simp [direction], map_neg]
        rfl
      · rfl
    rw [heq, fderiv_clm_apply h' (differentiableAt_const (c := direction i))]
    simp
  change fderiv ℝ (kcComp α d ε false) z (1,0) +
    fderiv ℝ (kcComp α d ε true) z (0,1) = 0
  rw [he, he, show direction false = -((0,1) : Point) by simp [direction], map_neg,
    (h.contDiffAt.isSymmSndFDerivAt (by simp)).eq]
  exact neg_add_cancel _

theorem kcComp_eq (ha : 1 < α) (d : ℝ) (hε : 0 < ε) (i : Bool) :
    kcComp α d ε i = scaled α 1 (cut d ε) i := by
  funext z
  by_cases hz : z = 0
  · subst z
    have ht : radius 0 < ε/2 := by simpa [radius, sqLen] using half_pos hε
    rw [kcComp, kc_zero_near α d hε ht, scaled, localized_of_const α (cut_zero_near d hε ht)]
    simp [component]
  rw [kcComp, kc, stream, ← scaled_gradient ha ((cut_smooth d ε).of_le (by simp)) 1 i hz,
    Real.one_rpow, one_mul]

theorem kdComp_eq_gradient (ha : 1 < α) (d : ℝ) (i : Bool) (hz : z ≠ 0) :
    kdComp α d i z = component i (rotatedGradient (outer d * green α) z) := by
  rw [kdComp, ← scaled_gradient ha ((outer_smooth d).of_le (by simp)) 1 i hz,
    Real.one_rpow, one_mul]

theorem kcComp_eq_kdComp (ha : 1 < α) (d : ℝ) (hε : 0 < ε) (i : Bool)
    (hz : ε < radius z) : kcComp α d ε i z = kdComp α d i z := by
  have ht := cut_eq_away d hε hz
  rw [kcComp_eq ha d hε, kdComp, scaled, scaled, localized, localized,
    ht.eq_of_nhds, rotatedGradient, rotatedGradient, ht.fderiv_eq]

theorem kcComp_support (α ε : ℝ) (hd : 0 < d) (i : Bool) (z : Point)
    (hz : kcComp α d ε i z ≠ 0) : ‖z‖ ≤ d := by
  apply kc_support α ε hd
  intro h
  exact hz (by simp [kcComp, h, component])

theorem kdComp_support (α : ℝ) (hd : 0 < d) (i : Bool) (z : Point)
    (hz : kdComp α d i z ≠ 0) : ‖z‖ ≤ d := by
  by_contra! h
  apply hz
  rw [kdComp, scaled, localized_of_const α (outer_zero_away hd h)]
  simp [component]

theorem kcComp_smooth (α d : ℝ) (hε : 0 < ε) (i : Bool) :
    ContDiff ℝ ∞ (kcComp α d ε i) := by
  cases i
  · exact (kc_smooth α d hε).fst
  · exact (kc_smooth α d hε).snd

theorem kcComp_compact (α ε : ℝ) (hd : 0 < d) (i : Bool) :
    HasCompactSupport (kcComp α d ε i) :=
  (kc_compact α ε hd).comp_left (g := component i) (by simp [component])

theorem Kd_component (α d : ℝ) (i : Bool) (f : Field) (x : Point) :
    component i (Kd α d f x) = action (kdComp α d i) f x := by
  cases i <;> rfl

theorem Kd_potential (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    {f : Field} (hf : ContDiff ℝ 1 f) (x : Point) :
    Integrable (fun z => (outer d * green α) z • rotatedGradient f (x-z)) ∧
      Kd α d f x = ∫ z, (outer d * green α) z • rotatedGradient f (x-z) :=
  squareVelocity_eq ha hb hd (fun _ => rfl) hf x

theorem Kd_principal (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    {f : Field} (hf : ContDiff ℝ 1 f) (i : Bool) (x : Point) :
    Tendsto (fun r => ∫ z in exterior r, kdComp α d i z * f (x-z))
      (𝓝[>] (0 : ℝ)) (𝓝 (component i (Kd α d f x))) := by
  rw [Kd_component]
  exact square_principal ha hb zero_lt_one hd (fun _ => rfl) hf i x

end GsqgSingular.EarlyKernel
