/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelOrders

@[expose] public section

/-!
# Symmetric disk deletion in the differentiated graph potential

The graph differences already make the integrands absolutely integrable.
The exterior integrals have the same limit. Their error estimate holds
uniformly in all vertical labels and components, with the total-order
horizontal charge retained.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet

variable {ι : Type*} [Fintype ι] {α c ω y Q W R : ℝ} {E : Set ℝ}
  {χ : ℝ → ℝ} {q : ℝ → ℂ} {a : ι → ℝ → ℂ} {k costs : ι → ℝ} {i : ι}

theorem nearMass_zero (hb : α < 2) :
    Tendsto (PV.nearMass α) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hh : Continuous (PV.nearMass α) :=
    continuous_const.mul ((continuous_id'.rpow_const
      (fun _ => Or.inr (sub_pos.mpr hb).le)).div_const _)
  have he : PV.nearMass α 0 = 0 := by
    simp [PV.nearMass,Real.zero_rpow (sub_pos.mpr hb).ne']
  have ht : Tendsto (PV.nearMass α) (𝓝[>] (0:ℝ)) (𝓝 (PV.nearMass α 0)) :=
    (hh.continuousAt (x := 0)).continuousWithinAt
  rwa [he] at ht

def exteriorMode (α c : ℝ) (χ : ℝ → ℝ) (q : ℝ → ℂ)
    (ω : ℝ) (k : ι → ℝ) (a : ι → ℝ → ℂ) (R y : ℝ) :=
  ∫ z in PV.exterior R, modeDensity α c χ q ω k a y z ∂strip

theorem mode_core_error (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχm : Measurable χ) (hχ : ∀ r, |χ r| ≤ 1) (hq : Profile E q Q)
    (h : Inputs E ω k a i W costs) (hR : 0 < R) (hy : y ∈ E) :
    W * ‖mode α c χ q ω k a y - exteriorMode α c χ q ω k a R y‖ ≤
      c * Q * 8^Fintype.card ι * (∏ j, costs j) * PV.nearMass α R := by
  have hW := zero_le_one.trans h.positive
  have hQ := hq.nonneg
  have hp := h.prod_nonneg
  have hi := modeDensity_integrable ha hb hc hχm hχ hq h hy
  have he := integral_add_compl (PV.core_measurable R) hi
  rw [PV.compl_core] at he
  rw [mode,exteriorMode,← he,add_sub_cancel_right,← Real.norm_of_nonneg hW,← norm_smul,
    ← integral_smul]
  refine core_error hb hR (by positivity) (Eventually.of_forall fun z => ?_)
  rw [norm_smul,Real.norm_of_nonneg hW]
  exact modeDensity_bound ha hb hc hχ hq h hy z

theorem mode_principal (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχm : Measurable χ) (hχ : ∀ r, |χ r| ≤ 1) (hq : Profile E q Q)
    (h : Inputs E ω k a i W costs) :
    TendstoUniformly (fun R (y : E) => exteriorMode α c χ q ω k a R y)
      (fun y => mode α c χ q ω k a y) (𝓝[>] (0:ℝ)) := by
  have ht := (nearMass_zero hb).const_mul (c * Q * 8^Fintype.card ι * ∏ j, costs j)
  rw [mul_zero] at ht
  refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hδ)] with R hR he
  intro y
  rw [dist_eq_norm]
  exact lt_of_le_of_lt ((le_mul_of_one_le_left (norm_nonneg _) h.positive).trans
    (mode_core_error ha hb hc hχm hχ hq h (show 0 < R from hR) y.property)) he

namespace Tuple
variable [DecidableEq ι] [Nonempty ι] {m : ℕ} (T : Tuple ι m)

def exteriorPart (R : ℝ) (j : Option ι → ℕ) :=
  exteriorMode T.α T.c T.χ (iteratedDeriv (j none) T.q) T.ω T.k (T.factors j) R

def exteriorJet (R : ℝ) (r : Fin (m+1)) (y : domain T.ε) :=
  ∑ j ∈ distributions ι r.val, (Nat.multinomial Finset.univ j : ℂ) * T.exteriorPart R j y

theorem core_estimate (hR : 0 < R) (r : Fin (m+1)) (y : domain T.ε) :
    P T.ω (∑ i, T.k i)^(m-r.val) * ‖coord (domain T.ε) m r T.output y -
      T.exteriorJet R r y‖ ≤ (Fintype.card ι + 1 : ℝ)^m *
      (T.c * T.Q * 8^Fintype.card ι * (∏ i, A T.ω (T.k i) (T.u i)) * PV.nearMass T.α R) := by
  rw [T.output_leibniz,exteriorJet,← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  refine coord_of_free T.scale T.k T.order (Nat.le_of_lt_succ r.isLt)
    (fun j => T.part j y - T.exteriorPart R j y) ?_
  intro j hj i hi hl
  have ht := (mem_distributions.mp hj).trans_le (Nat.le_of_lt_succ r.isLt)
  exact mode_core_error T.ha T.hb T.hc T.cutoff T.bound
    (T.weight.profile ((degree_le j none).trans ht))
    (jet_inputs T.upper T.scale T.k T.u (fun l => j (some l)) i hi hl) hR y.property

/-- Uniform convergence after deleting the same disk in all the
multinomial terms, including the top-order endpoint derivatives. -/
theorem principal_uniform :
    TendstoUniformly
      (fun R (p : Fin (m+1) × domain T.ε) => T.exteriorJet R p.1 p.2)
      (fun p => iteratedDerivWithin p.1.val (T.part 0) (domain T.ε) p.2) (𝓝[>] (0:ℝ)) := by
  let B := T.c * T.Q * 8^Fintype.card ι * ∏ i, A T.ω (T.k i) (T.u i)
  have ht := ((nearMass_zero T.hb).const_mul B).const_mul ((Fintype.card ι + 1:ℝ)^m)
  rw [mul_zero,mul_zero] at ht
  refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hδ)] with R hR he
  rintro ⟨r,y⟩
  have hh : coord (domain T.ε) m r T.output y =
      iteratedDerivWithin r.val (T.part 0) (domain T.ε) y := by
    rw [output,coord_ofContDiffOn]
  rw [dist_eq_norm]
  change ‖iteratedDerivWithin r.val (T.part 0) (domain T.ε) y - T.exteriorJet R r y‖ < δ
  rw [← hh]
  exact lt_of_le_of_lt ((le_mul_of_one_le_left (norm_nonneg _)
    (one_le_pow₀ (one_le_P T.scale _))).trans (T.core_estimate (show 0 < R from hR) r y)) he

end Tuple
end GsqgSingular.GraphKernel
