/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelOrders
public import GsqgSingular.GraphKernelSchur

@[expose] public section

/-!
# Bounds for the graph output and comparison of cutoffs

The distinguished input contributes only its supremum or its weighted
norm. All other costs are measured on the original vertical jet.
-/

noncomputable section
open MeasureTheory Set
namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet

namespace Tuple
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (T : Tuple ι m)

/-- Change only the horizontal scale and cutoff. -/
abbrev vary (ω : ℝ) (χ : ℝ → ℝ) (hs : 0 ≤ ω) (hc : Measurable χ) (hb : ∀ r, |χ r| ≤ 1) :
    Tuple ι m :=
  {T with ω := ω, χ := χ, scale := hs, cutoff := hc, bound := hb}

abbrev full : Tuple ι m := T.vary T.ω (fun _ => 1) T.scale measurable_const (by simp)

omit [Fintype ι] [DecidableEq ι] in
theorem profile : Profile (domain T.ε) T.q T.Q := by
  simpa using T.weight.profile (Nat.zero_le m)

def base (y : ℝ) := mode T.α T.c T.χ T.q T.ω T.k (fun i => value 0 (T.u i)) y

def cost (i : ι) (j : ι) :=
  if j = i then ‖component (domain T.ε) m 0 (T.u i)‖ else A T.ω (T.k j) (T.u j)

omit [Fintype ι] in
theorem free_inputs (i : ι) :
    Inputs (domain T.ε) T.ω T.k (fun j => value 0 (T.u j)) i 1 (T.cost i) := by
  refine ⟨fun _ => value_measurable _ _, le_rfl, ?_, ?_, ?_⟩
  · intro j
    unfold cost
    split
    · exact norm_nonneg _
    · exact A_nonneg T.scale _ _
  · intro y _ z _
    rw [one_mul, cost, ite_eq_left rfl]
    exact delta_free _ _ _ _ _ _
  · intro j hj y hy z hz
    rw [cost, ite_eq_right hj]
    simpa only [pow_zero, one_mul, delta] using
      (delta_le_A (k := T.k j) (h := 0) (j := 0) T.upper T.scale (T.u j) T.order hy hz)

theorem erase_cost (i : ι) :
    (∏ j ∈ Finset.univ.erase i, T.cost i j) =
      ∏ j ∈ Finset.univ.erase i, A T.ω (T.k j) (T.u j) :=
  Finset.prod_congr rfl fun _ hj => ite_eq_right (Finset.mem_erase.mp hj).1

theorem prod_cost (i : ι) :
    (∏ j, T.cost i j) = ‖component (domain T.ε) m 0 (T.u i)‖ *
      ∏ j ∈ Finset.univ.erase i, A T.ω (T.k j) (T.u j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), T.erase_cost, cost, ite_eq_left rfl]

/-- Both bounds of (nl:free) for every free index, including degree one. -/
theorem free (i : ι) :
    let D := T.c * T.Q * 8^Fintype.card ι *
        (∏ j ∈ Finset.univ.erase i, A T.ω (T.k j) (T.u j)) * ∫ z, majorant T.α z ∂strip
    (∀ y ∈ domain T.ε, ‖T.base y‖ ≤ D * ‖component (domain T.ε) m 0 (T.u i)‖) ∧
      tau T.q T.base ≤ D * tau T.q (value 0 (T.u i)) := by
  have h := T.free_inputs i
  refine ⟨fun _ hy => ?_, ?_⟩
  · have hh := mode_bound T.ha T.hb T.hc T.cutoff T.bound T.profile h hy
    rw [one_mul, T.prod_cost] at hh
    exact hh.trans_eq (by ring)
  · have hh := (mode_tau T.ha T.hb T.hc T.cutoff T.bound
      (isCompact_iff_compactSpace.mpr inferInstance) T.profile h
      (fun y _ => value_le 0 (T.u i) y)).2
    rw [T.erase_cost] at hh
    exact hh

/-- The same two estimates for the difference from the full kernel. -/
theorem cutoff_free {R : ℝ} (hR : 0 < R) (hsame : ∀ r, |r| ≤ R → T.χ r = 1)
    (hχ : ∀ r, T.χ r ∈ Icc (0:ℝ) 1) (i : ι) :
    let D := T.c * T.Q * 8^Fintype.card ι *
        (∏ j ∈ Finset.univ.erase i, A T.ω (T.k j) (T.u j)) * (6 * tailMass T.α R)
    (∀ y ∈ domain T.ε, ‖T.base y - T.full.base y‖ ≤ D * ‖component (domain T.ε) m 0 (T.u i)‖) ∧
      tau T.q (fun y => T.base y - T.full.base y) ≤ D * tau T.q (value 0 (T.u i)) := by
  have h := T.free_inputs i
  refine ⟨fun _ hy => ?_, ?_⟩
  · have hh := mode_cutoff_error T.ha T.hb T.hc T.cutoff hχ hR hsame T.profile h hy
    rw [one_mul, T.prod_cost] at hh
    exact hh.trans_eq (by ring)
  · have hh := mode_cutoff_tau T.ha T.hb T.hc T.cutoff hχ hR hsame
      (isCompact_iff_compactSpace.mpr inferInstance) T.profile h
      (fun y _ => value_le 0 (T.u i) y)
    rw [T.erase_cost] at hh
    exact hh

variable [Nonempty ι]

theorem base_eq (y : domain T.ε) :
    T.base y = coord (domain T.ε) m 0 T.output y := (T.output_apply y).symm

/-- The subtraction takes place at the level of genuine jets. -/
theorem total_difference {ω : ℝ} {χ : ℝ → ℝ}
    {hs : 0 ≤ ω} {hc : Measurable χ} {hb : ∀ r, |χ r| ≤ 1} {B : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ r : Fin (m+1), ∀ j ∈ distributions ι r.val, ∀ i,
      j (some i) + (m-r.val) ≤ m → (∀ l, l ≠ i → j (some l) + 1 ≤ m) →
      ∀ y : domain T.ε, P T.ω (T.k i) ^ (m-r.val) *
        ‖T.part j y - (T.vary ω χ hs hc hb).part j y‖ ≤ B) :
    A T.ω (∑ i, T.k i) (T.output - (T.vary ω χ hs hc hb).output) ≤
      (m+1 : ℝ) * (Fintype.card ι + 1 : ℝ)^m * B := by
  let S := T.vary ω χ hs hc hb
  refine A_of_free T.scale T.k T.order (T.output - S.output) hB
    (fun j y => T.part j y - S.part j y) ?_ h
  intro r y
  rw [map_sub, sub_apply, T.output_leibniz, S.output_leibniz, ← Finset.sum_sub_distrib]
  simp only [mul_sub]

/-- Cutoff comparison in the total-order norm, with the same polynomial
degree in the arity as in the original estimate. -/
theorem cutoff_total {R : ℝ} (hR : 0 < R) (hsame : ∀ r, |r| ≤ R → T.χ r = 1)
    (hχ : ∀ r, T.χ r ∈ Icc (0:ℝ) 1) :
    A T.ω (∑ i, T.k i) (T.output - T.full.output) ≤ (m+1 : ℝ) * (Fintype.card ι + 1 : ℝ)^m *
      (T.c * T.Q * 8^Fintype.card ι * (∏ i, A T.ω (T.k i) (T.u i)) *
        (6 * tailMass T.α R)) := by
  have hQ := T.profile.nonneg
  have hc := T.hc
  have hp : 0 ≤ ∏ i, A T.ω (T.k i) (T.u i) :=
    Finset.prod_nonneg fun _ _ => A_nonneg T.scale _ _
  have ht : 0 ≤ tailMass T.α R := by
    have hα := sub_pos.mpr T.ha
    unfold tailMass
    positivity
  unfold full
  refine T.total_difference (by positivity) ?_
  intro r j hj i hi hl y
  have hj' := (mem_distributions.mp hj).trans_le (Nat.le_of_lt_succ r.isLt)
  exact mode_cutoff_error T.ha T.hb T.hc T.cutoff hχ hR hsame
    (T.weight.profile ((degree_le j none).trans hj'))
    (jet_inputs T.upper T.scale T.k T.u (fun l => j (some l)) i hi hl) y.property

end Tuple
end GsqgSingular.GraphKernel
