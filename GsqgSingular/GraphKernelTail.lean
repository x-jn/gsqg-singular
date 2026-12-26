/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelConvergence

@[expose] public section

/-!
# Quantitative mixed derivative bounds for omitted degrees

The order m norm of the input need only be finite. The parameter t can
be chosen large at a fixed cost t^m. The omitted degrees then start
with a power d+1 of a number controlled at first order.
-/

noncomputable section
open MeasureTheory Set
namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet

variable {m h : ℕ} {ε ω t : ℝ} {μ : Measure ℝ}
  {u : ℝ → Jet (domain ε) m} {r : Fin (m+1)}

def tailRatio (hm : 0 < m) (μ : Measure ℝ) (t ω : ℝ) (u : ℝ → Jet (domain ε) m) :=
  16 * (mass μ ω (fun k => firstJet hm (u k)) + mass μ ω u / t)

theorem tailRatio_nonneg (hm : 0 < m) (μ : Measure ℝ) (ht : 1 ≤ t)
    (hω : 0 ≤ ω) (u : ℝ → Jet (domain ε) m) : 0 ≤ tailRatio hm μ t ω u :=
  mul_nonneg (by norm_num) (add_nonneg (mass_nonneg μ hω _)
    (div_nonneg (mass_nonneg μ hω u) (zero_le_one.trans ht)))

theorem tailRatio_reserve (hm : 0 < m) (hu : Data μ ω u) (hω : 0 ≤ ω) (t : ℝ) :
    8 * (∫ k, reserve hm (fun _ => 1) t ω u k ∂μ) = tailRatio hm μ t ω u * (1/2) := by
  rw [(hu.unitWeight.reserve_integral hω hm t).2]
  simp only [weightedMass,tailRatio,mass,one_mul]
  ring

def tailConstant (D : KernelData ε m) (t : ℝ) :=
  Series.majorant m (tameConstant D t) 1 (1/2)

theorem tailConstant_nonneg (D : KernelData ε m) (ht : 1 ≤ t) : 0 ≤ tailConstant D t := by
  have hb := tameConstant_nonneg D ht
  unfold tailConstant Series.majorant
  exact tsum_nonneg fun n => by positivity

variable [SigmaFinite μ]

theorem mixedSeries_tail (D : KernelData ε m) (hω : 0 ≤ ω) (hu : Data μ ω u)
    (ht : 1 ≤ t) (hs : tailRatio D.order μ t ω u ≤ 1)
    (d : ℕ) (hr : h ≤ m-r.val) (X : ℝ) :
    ‖mixedSeries μ D hω u r h X - ∑ n ∈ Finset.range d, mixedTerm μ D hω u r h n X‖ ≤
      tailRatio D.order μ t ω u ^ (d+1) * tailConstant D t := by
  let q := tailRatio D.order μ t ω u
  have hq : 0 ≤ q := tailRatio_nonneg D.order μ ht hω u
  have hl : mass μ ω (fun k => firstJet D.order (u k)) < 1/8 := by
    unfold tailRatio at hs
    linarith [div_nonneg (mass_nonneg μ hω u) (zero_le_one.trans ht)]
  let g := fun n : ℕ => tameConstant D t * ((n:ℝ)+1)^m * (1/2)^n
  have hc := tameConstant_nonneg D ht
  have hg : Summable g := Series.summable_majorant m _ hc
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hg' (n : ℕ) : 0 ≤ g n := by unfold g; positivity
  have he (n : ℕ) : ‖mixedTerm μ D hω u r h n X‖ ≤ q^(n+1)*g (n+1) := by
    obtain ⟨hi,hb⟩ := outputCost_integral (ι := Fin (n+1)) D hω hu.unitWeight ht
    refine ((mixedTerm_bound D hω u hr n X hi).trans hb).trans_eq ?_
    simp only [Fintype.card_fin,tailRatio_reserve D.order hu hω,q,g,mul_pow]
    ring
  have hh (n : ℕ) : ‖mixedTerm μ D hω u r h (n+d) X‖ ≤ q^(d+1)*g (n+(d+1)) := by
    refine (he (n+d)).trans ?_
    rw [Nat.add_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hs (Nat.le_add_left _ _)) (hg' _)
  have H := (hasSum_nat_add_iff' d).mpr (mixedTerm_summable D hω hu hl hr X).hasSum
  have hg₁ := ((summable_nat_add_iff (d+1)).mpr hg).hasSum.mul_left (q^(d+1))
  refine (H.norm_le_of_bounded hg₁ hh).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq _))
  have ht' : tailConstant D t = ∑' n, g n := by
    simp only [tailConstant,Series.majorant,one_mul,g]
  rw [ht',← hg.sum_add_tsum_nat_add (d+1)]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => hg' _)

/-- The omitted terms of the actual graph field, with total order
h+r ≤ m inclusive. The first omitted degree is d+1. -/
theorem mixedDerivative_tail (D : KernelData ε m)
    {p : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {f : Field}
    (hq : D.q = fun t => (p t:ℂ)) (hK : Agrees K D.α D.c D.χ)
    (hu : Data μ ω u) (hω : 0 ≤ ω) (hs : mass μ ω (fun k => firstJet D.order (u k)) ≤ 1/32)
    (hf : Measurable f) (hrep : Represents μ u f)
    (ht : 1 ≤ t) (hl : tailRatio D.order μ t ω u ≤ 1)
    (d : ℕ) (hr : h ≤ m-r.val) (X : ℝ) (y : domain ε) :
    ‖mixedDerivative ε ω K p f r.val h X y -
      ∑ n ∈ Finset.range d, mixedTerm μ D hω u r h n X y‖ ≤
        tailRatio D.order μ t ω u ^ (d+1) * tailConstant D t := by
  have he : (∑ n ∈ Finset.range d, mixedTerm μ D hω u r h n X) y =
      ∑ n ∈ Finset.range d, mixedTerm μ D hω u r h n X y :=
    map_sum (ContinuousMap.evalCLM ℝ y) (fun n => mixedTerm μ D hω u r h n X) _
  rw [mixedDerivative,(graph_mixed D hq hK hu hω hs hf hrep r).2.2 h hr X y,← he]
  have H := mixedSeries_tail D hω hu ht hl d hr X
  exact (ContinuousMap.norm_coe_le_norm
    (mixedSeries μ D hω u r h X - ∑ n ∈ Finset.range d, mixedTerm μ D hω u r h n X) y).trans H

end GsqgSingular.GraphKernel
