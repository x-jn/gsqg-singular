/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyRate
public import GsqgSingular.BareTangentBack

@[expose] public section

/-!
# Horizontal radius for the family of moving ellipses
-/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology ContDiff
namespace GsqgSingular.BareGlue

variable {S G t : ℝ} {g χ : ℝ → ℝ}

def duration (S G : ℝ) (g : ℝ → ℝ) (t : ℝ) := (g S^2)⁻¹ + ∫ u in t..S, G / (g u)^2

def breadth (S G : ℝ) (g : ℝ → ℝ) (t : ℝ) := g t ^ 2 * duration S G g t

def breadthRate (S G : ℝ) (g χ : ℝ → ℝ) (t : ℝ) := 2*χ t*breadth S G g t-G

theorem duration_cont (hg : ContinuousOn g (Icc 0 S)) (hp : ∀ s ∈ Icc 0 S, 0 < g s)
    (hs : 0 ≤ S) (G : ℝ) : ContinuousOn (duration S G g) (Icc 0 S) := by
  have hi : IntegrableOn (fun s => G / (g s)^2) (uIcc 0 S) := by
    rw [uIcc_of_le hs]
    exact (continuousOn_const.div (hg.pow 2) (fun s ht =>
      pow_ne_zero _ (hp s ht).ne')).integrableOn_compact isCompact_Icc
  have hc := intervalIntegral.continuousOn_primitive_interval_left hi
  rw [uIcc_of_le hs] at hc
  exact continuousOn_const.add hc

theorem duration_deriv (hg : ContinuousOn g (Icc 0 S)) (hp : ∀ s ∈ Icc 0 S, 0 < g s)
    (ht : t ∈ Ioo 0 S) (G : ℝ) : HasDerivAt (duration S G g) (-(G / (g t)^2)) t := by
  have h : ContinuousOn (fun s => G / (g s)^2) (Icc 0 S) :=
    continuousOn_const.div (hg.pow 2) fun s hs => pow_ne_zero _ (hp s hs).ne'
  exact (intervalIntegral.integral_hasDerivAt_left
    ((h.mono (Icc_subset_Icc_left ht.1.le)).intervalIntegrable_of_Icc ht.2.le)
    ((h.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (h.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_add _


theorem breadth_cont (hg : ContinuousOn g (Icc 0 S)) (hp : ∀ s ∈ Icc 0 S, 0 < g s)
    (hs : 0 ≤ S) (G : ℝ) : ContinuousOn (breadth S G g) (Icc 0 S) :=
  (hg.pow 2).mul (duration_cont hg hp hs G)

theorem breadthRate_cont (hg : ContinuousOn g (Icc 0 S)) (hp : ∀ s ∈ Icc 0 S, 0 < g s)
    (hs : 0 ≤ S) (hχ : ContinuousOn χ (Icc 0 S)) (G : ℝ) :
    ContinuousOn (breadthRate S G g χ) (Icc 0 S) :=
  ((continuousOn_const.mul hχ).mul (breadth_cont hg hp hs G)).sub continuousOn_const

theorem breadth_deriv (hg : ContinuousOn g (Icc 0 S)) (hp : ∀ s ∈ Icc 0 S, 0 < g s)
    (ht : t ∈ Ioo 0 S) (he : HasDerivAt g (χ t * g t) t) (G : ℝ) :
    HasDerivAt (breadth S G g) (breadthRate S G g χ t) t := by
  have hgt := hp t (Ioo_subset_Icc_self ht)
  refine ((he.pow 2).mul (duration_deriv hg hp ht G)).congr_deriv ?_
  unfold breadthRate breadth
  norm_num
  field_simp
  ring

theorem breadth_lower (hg : ContinuousOn g (Icc 0 S)) (hp : ∀ s ∈ Icc 0 S, 0 < g s)
    (he : ∀ s ∈ Ioo 0 S, HasDerivAt g (χ s * g s) s)
    (hχ : ∀ s ∈ Icc 0 S, 2*χ s ≤ G) (ht : t ∈ Icc 0 S) :
    1 ≤ breadth S G g t := by
  let q := fun s => duration S G g s - (g s^2)⁻¹
  have hs : 0 ≤ S := ht.1.trans ht.2
  have hder (s : ℝ) (hr : s ∈ Ioo 0 S) :
      HasDerivAt q ((2*χ s-G)/g s^2) s := by
    have hv := hp s (Ioo_subset_Icc_self hr)
    refine ((duration_deriv hg hp hr G).sub (((he s hr).pow 2).inv
      (pow_ne_zero _ hv.ne'))).congr_deriv ?_
    norm_num
    field_simp
    ring

  have hq : AntitoneOn q (Icc 0 S) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · exact (duration_cont hg hp hs G).sub ((hg.pow 2).inv₀
        fun s hr => pow_ne_zero _ (hp _ hr).ne')
    · intro s hr
      rw [interior_Icc] at hr
      exact (hder s hr).differentiableAt.differentiableWithinAt
    intro s hr
    rw [interior_Icc] at hr
    rw [(hder s hr).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hχ s (Ioo_subset_Icc_self hr))) (sq_nonneg _)
  have hk := hq ht (right_mem_Icc.mpr hs) ht.2
  have h₀ : q S = 0 := by simp [q,duration]
  rw [h₀,show q t = duration S G g t - (g t^2)⁻¹ from rfl,sub_nonneg,← one_div] at hk
  exact (div_le_iff₀' (pow_pos (hp t ht) _)).mp hk

theorem breadth_upper (hg : ContinuousOn g (Icc 0 S)) (hp : ∀ s ∈ Icc 0 S, 0 < g s)
    (hr : ∀ s ∈ Icc 0 S, ∀ u ∈ Icc s S, g s ≤ 2*g u)
    (hS : S ≤ 1) (hG : 1 ≤ G) (ht : t ∈ Icc 0 S) : breadth S G g t ≤ 8*G := by
  have h₀ : 0 ≤ G := zero_le_one.trans hG
  have hc : ContinuousOn (fun s => G / (g s)^2) (Icc 0 S) :=
    continuousOn_const.div (hg.pow 2) fun s hs => pow_ne_zero _ (hp s hs).ne'
  have hq (s : ℝ) (hs : s ∈ Icc t S) : g t^2 / g s^2 ≤ 4 :=
    BareTangent.ratio_sq (hp t ht) (hp s (Icc_subset_Icc_left ht.1 hs)) (hr t ht s hs)

  have h : (∫ s in t..S, g t^2 * (G/g s^2)) ≤ ∫ _ in t..S, G*4 := by
    refine intervalIntegral.integral_mono_on ht.2
      (((hc.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2).const_mul _)
      intervalIntegrable_const ?_
    intro s hs
    rw [show g t^2 * (G/g s^2) = G * (g t^2 / g s^2) by ring]
    exact mul_le_mul_of_nonneg_left (hq s hs) h₀
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at h
  rw [breadth,duration,mul_add,← div_eq_mul_inv]
  have ht₁ : S-t ≤ 1 := by linarith [ht.1]
  linarith only [hq S (right_mem_Icc.mpr ht.2),h,hG,
    mul_le_mul_of_nonneg_right ht₁ (show 0 ≤ G*4 by positivity)]

end GsqgSingular.BareGlue
