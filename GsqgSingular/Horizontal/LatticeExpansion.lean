/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeProjection
public import GsqgSingular.GraphLevelErrorAnalytic

@[expose] public section

/-!
# Summing positive arities and comparing the resulting operators

One family is supplied at each positive arity. All lattice projections
act after the convolution, and all bounds refer to the same capped
path norm. Both coefficient differences and differences of the input
are retained in the comparison estimate.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Set
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {ι : Type*} [Fintype ι] {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {U : ι → Weights T}
    {E : Set ℝ} [CompactSpace E] {m : ℕ}

theorem Family.operator_sub {H F F' : Family G U W E m}
    (h : ∀ k, H.symbol k = F.symbol k - F'.symbol k) (K : ℝ≥0∞) :
    H.operator K = F.operator K - F'.operator K := by
  apply ContinuousMultilinearMap.ext
  intro u
  have hs := H.hasSum u
  have ht := (F.hasSum u).sub (F'.hasSum u)
  have he : H.term u = F.term u - F'.term u := by
    funext k
    simp only [Family.term, h, sub_apply, map_sub, Pi.sub_apply]
  rw [he] at hs
  exact hs.unique ht

/-- The constant B multiplies the entire coefficient estimate. -/
structure Expansion (G : Grid) (W : Weights T) (E : Set ℝ) [CompactSpace E]
    (m : ℕ) (B A : ℝ) where
  family : ∀ n : ℕ, Family G (fun _ : Fin (n+1) => W) W E m
  B_nonneg : 0 ≤ B
  A_nonneg : 0 ≤ A
  bound : ∀ n : ℕ, (family n).cost ≤ B * (↑(n+1) + 1 : ℝ)^m * A^(n+1)

namespace Expansion
variable {a b c r : ℝ} (F : Expansion G W E m b a)

def series (K : ℝ≥0∞) :
    FormalMultilinearSeries ℂ (Space G K W E m) (Space G K W E m)
  | 0 => 0
  | n+1 => (F.family n).operator K

def nonlinear (K : ℝ≥0∞) :
    FormalMultilinearSeries ℂ (Space G K W E m) (Space G K W E m)
  | 0 => 0
  | 1 => 0
  | n+2 => (F.family (n+1)).operator K

theorem bounds (K : ℝ≥0∞) : Series.Bound (F.series K) m b a := by
  refine ⟨F.B_nonneg,F.A_nonneg,?_⟩
  have hb := F.B_nonneg
  intro n
  match n with
  | 0 => rw [series, norm_zero]; positivity
  | n+1 => exact ((F.family n).operator_norm K).trans (F.bound n)

theorem nonlinear_bounds (K : ℝ≥0∞) : Series.Bound (F.nonlinear K) m b a := by
  refine ⟨F.B_nonneg,F.A_nonneg,?_⟩
  have hb := F.B_nonneg
  have ha := F.A_nonneg
  intro n
  match n with
  | 0 => rw [nonlinear, norm_zero]; positivity
  | 1 => rw [nonlinear, norm_zero]; positivity
  | n+2 => exact ((F.family (n+1)).operator_norm K).trans (F.bound (n+1))

theorem hasSum {x : Space G K W E m} (hx : a * ‖x‖ < 1) :
    HasSum (fun n => (F.family n).operator K (fun _ => x)) ((F.series K).sum x) := by
  have hs := (F.series K).hasSum (x := x) (by simpa using (F.bounds K).in_radius hx)
  have h := (hasSum_nat_add_iff' 1).mpr hs
  simp only [Finset.sum_range_one, series, zero_apply, sub_zero] at h
  exact h

theorem split {x : Space G K W E m} (hx : a * ‖x‖ < 1) :
    (F.series K).sum x = (F.family 0).operator K (fun _ => x) + (F.nonlinear K).sum x := by
  have h := (hasSum_nat_add_iff' 1).mpr (F.hasSum hx)
  have h' := (hasSum_nat_add_iff' 2).mpr ((F.nonlinear K).hasSum (x := x)
    (by simpa using (F.nonlinear_bounds K).in_radius hx))
  simp only [Finset.sum_range_one] at h
  simp [Finset.sum_range_succ, nonlinear] at h'
  exact sub_eq_iff_eq_add'.mp (h.unique h')

theorem analytic {x : Space G K W E m} (hx : a * ‖x‖ < 1) :
    AnalyticAt ℂ (F.series K).sum x := (F.bounds K).analytic hx

theorem lipschitz (hr : a*r < 1) {x y : Space G K W E m} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖(F.series K).sum x - (F.series K).sum y‖ ≤
      Series.majorant (m+1) (b * 2^m * a) a r * ‖x-y‖ :=
  GraphLevel.ErrorMode.Family.series_lipschitz (F.bounds K) hr hx hy

/-- All terms are summed before applying the output mask. -/
theorem project_lipschitz (s : Set ℤ) (hr : a*r < 1) {x y : Space G K W E m}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖(project G K W s).map E m ((F.series K).sum x - (F.series K).sum y)‖ ≤
      Series.majorant (m+1) (b * 2^m * a) a r * ‖x-y‖ :=
  (project_contract _ _).trans (F.lipschitz hr hx hy)

theorem quadratic (hr : a*r < 1) (x u v : Space G K W E m)
    (hs : ‖x‖ + (‖u‖ + ‖v‖) ≤ r) :
    let Q := (F.nonlinear K).sum
    let C := Series.constant m b a r
    ‖Q x‖ ≤ C * ‖x‖^2 ∧ (∀ z, ‖fderiv ℂ Q x z‖ ≤ C * ‖x‖ * ‖z‖) ∧
    ‖Q (x+u) - Q (x+v) - fderiv ℂ Q x (u-v)‖ ≤ C * (‖u‖+‖v‖) * ‖u-v‖ := by
  have hx : ‖x‖ ≤ r := (le_add_of_nonneg_right (by positivity)).trans hs
  have h := F.nonlinear_bounds K
  exact ⟨h.quadratic hr rfl rfl hx, h.tangent hr rfl hx, h.remainder hr hs⟩

variable {F} {F' : Expansion G W E m b a} {H : Expansion G W E m c a}

theorem difference (h : ∀ n k,
    (H.family n).symbol k = (F.family n).symbol k - (F'.family n).symbol k) (K : ℝ≥0∞) :
    H.series K = F.series K - F'.series K := by
  funext n
  rw [FormalMultilinearSeries.sub_apply]
  cases n with
  | zero => simp [series]
  | succ n => exact Family.operator_sub (h n) K

theorem difference_sum (h : ∀ n k,
    (H.family n).symbol k = (F.family n).symbol k - (F'.family n).symbol k)
    {x : Space G K W E m} (hx : a * ‖x‖ < 1) :
    (H.series K).sum x = (F.series K).sum x - (F'.series K).sum x := by
  rw [difference h]
  exact ((F.series K).summable (x := x) (by simpa using (F.bounds K).in_radius hx)).tsum_sub
    ((F'.series K).summable (x := x) (by simpa using (F'.bounds K).in_radius hx))

theorem compare (h : ∀ n k,
    (H.family n).symbol k = (F.family n).symbol k - (F'.family n).symbol k)
    (s : Set ℤ) (hr : a*r < 1) {x y : Space G K W E m} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖(project G K W s).map E m
      (((F.series K).sum x - (F'.series K).sum x) -
       ((F.series K).sum y - (F'.series K).sum y))‖ ≤
      Series.majorant (m+1) (c * 2^m * a) a r * ‖x-y‖ := by
  rw [← difference_sum h ((mul_le_mul_of_nonneg_left hx H.A_nonneg).trans_lt hr),
    ← difference_sum h ((mul_le_mul_of_nonneg_left hy H.A_nonneg).trans_lt hr)]
  exact H.project_lipschitz s hr hx hy

end Expansion
end GsqgSingular.Horizontal.Capped
