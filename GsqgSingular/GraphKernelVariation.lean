/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelBounds
public import GsqgSingular.GraphKernelScale

@[expose] public section

/-!
# Scale variation of a complete multilinear mode

The unscaled differences keep their original frequencies. The second
tuple enters only to justify integrability before changing variables.
All final costs are measured at the first scale.
-/

noncomputable section
open Set MeasureTheory Filter

namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet

variable {α c D t ω W Q : ℝ} {χ : ℝ → ℝ}

/-- Horizontal change of variables on the strip. -/
theorem strip_dilation {F : Point → ℂ} (ht : 0 < t) (hm : Measurable F)
    (hi : Integrable F strip) :
    Integrable (fun z : Point => t⁻¹ • F (z.1/t,z.2)) strip ∧
      (∫ z : Point, t⁻¹ • F (z.1/t,z.2) ∂strip) = ∫ z, F z ∂strip := by
  let G (z : Point) := F (z.1/t,z.2)
  have hG : Measurable G := hm.comp (f := fun z : Point => (z.1/t,z.2)) (by fun_prop)
  have hI : Integrable G strip := by
    apply (integrable_prod_iff' hG.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hi.prod_left_ae] with v hv using hv.comp_div ht.ne'
    · have he (v : ℝ) : (∫ r : ℝ, ‖G (r,v)‖) = |t| • ∫ r : ℝ, ‖F (r,v)‖ :=
        Measure.integral_comp_div (fun r : ℝ => ‖F (r,v)‖) t
      simp_rw [he]
      exact hi.norm.integral_prod_right.smul |t|
  refine ⟨hI.smul t⁻¹, ?_⟩
  change (∫ z, t⁻¹ • G z ∂strip) = _
  rw [integral_smul, integral_prod_symm _ hI, integral_prod_symm _ hi]
  have he (v : ℝ) : (∫ r : ℝ, G (r,v)) = |t| • ∫ r : ℝ, F (r,v) :=
    Measure.integral_comp_div (fun r : ℝ => F (r,v)) t
  simp_rw [he, abs_of_pos ht, integral_smul, inv_smul_smul₀ ht.ne']

variable {ι : Type*} [Fintype ι] {i : ι} {k A : ι → ℝ} {q : ℝ → ℂ} {E : Set ℝ}
  {a : ι → ℝ → ℂ} {y : ℝ}

def variation (α c : ℝ) (χ : ℝ → ℝ) (q : ℝ → ℂ) (ω t : ℝ) (k : ι → ℝ)
    (a : ι → ℝ → ℂ) (y : ℝ) (z : Point) : ℂ :=
  t⁻¹ • modeDensity α c χ q (t*ω) k a y (z.1/t,z.2) - modeDensity α c χ q ω k a y z

theorem variation_eq (α c : ℝ) (χ : ℝ → ℝ) (q : ℝ → ℂ) (ω y : ℝ) (ht : 0 < t)
    (k : ι → ℝ) (a : ι → ℝ → ℂ) (z : Point) :
    variation α c χ q ω t k a y z =
      (t⁻¹ • coefficient (Fintype.card ι - 1) α c χ q y (z.1/t,z.2) -
        coefficient (Fintype.card ι - 1) α c χ q y z) * ∏ j, delta ω (k j) y (a j) z := by
  have he (j : ι) : delta (t*ω) (k j) y (a j) (z.1/t,z.2) = delta ω (k j) y (a j) z := by
    simp only [delta, show t*ω*k j*(z.1/t) = ω*k j*z.1 by field_simp]
  simp only [variation, modeDensity, he, sub_mul, smul_mul_assoc]

theorem variation_integral (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c) (ht : 0 < t)
    (hχ : LogCutoff χ D) (hq : Profile E q Q) (h : Inputs E ω k a i W A)
    (h' : Controlled E (t*ω) k a) (hy : y ∈ E) :
    Integrable (variation α c χ q ω t k a y) strip ∧
      (∫ z, variation α c χ q ω t k a y z ∂strip) =
      mode α c χ q (t*ω) k a y - mode α c χ q ω k a y := by
  have hm := hχ.differentiable.continuous.measurable
  have hi := modeDensity_integrable ha hb hc hm hχ.bound hq h hy
  have hi' := h'.integrable ha hb hc hm hχ.bound hq hy
  obtain ⟨hI,he⟩ := strip_dilation ht
    (modeDensity_measurable _ _ _ _ _ hm hq.continuous h.measurable) hi'
  refine ⟨hI.sub hi, ?_⟩
  rw [mode, mode, ← he, ← integral_sub hI hi]
  rfl

def variationCost (c D t : ℝ) (n : ℕ) := 32*c*(5+D)*32^(n-1)*|t-1|

theorem variationCost_nonneg (hc : 0 ≤ c) (hD : 0 ≤ D) (t : ℝ) (n : ℕ) :
    0 ≤ variationCost c D t n := by unfold variationCost; positivity

/-- The scale error retains the free difference. -/
theorem variation_single [DecidableEq ι] (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : LogCutoff χ D) (hq : Profile E q Q) (h : Inputs E ω k a i W A)
    (ht : t ∈ Icc (1/2:ℝ) 2) (hy : y ∈ E) {z : Point} (hr : z.1 ≠ 0) :
    ‖variation α c χ q ω t k a y z‖ ≤
      (variationCost c D t (Fintype.card ι) * ∏ j ∈ Finset.univ.erase i, A j) *
        (‖q (y-z.2)‖ * ‖delta ω (k i) y (a i) z‖ * majorant α z) := by
  have ht' : 0 < t := by linarith [ht.1]
  rw [variation_eq α c χ q ω y ht']
  by_cases hz : y-z.2 ∈ E
  · let s := Finset.univ.erase i
    have hs : s.card = Fintype.card ι - 1 := by simp [s]
    let d j := ‖delta ω (k j) y (a j) z‖
    have hp : (∏ j ∈ s, d j) ≤ (∏ j ∈ s, 2 * A j) * PV.radius z ^ (Fintype.card ι - 1) := by
      refine (Finset.prod_le_prod₀ (fun j _ => show 0 ≤ d j from norm_nonneg _)
        (fun j hj => h.rest j (Finset.mem_erase.mp hj).1 y hy z hz)).trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, hs]
    have hrest' : 0 ≤ ∏ j ∈ s, 2 * A j :=
      Finset.prod_nonneg fun j _ => mul_nonneg (by norm_num) (h.nonneg j)
    rw [norm_mul, norm_prod,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i : i ∈ (Finset.univ : Finset ι))]
    let K := t⁻¹ • coefficient (Fintype.card ι - 1) α c χ q y (z.1/t,z.2) -
      coefficient (Fintype.card ι - 1) α c χ q y z
    calc
      _ ≤ ‖K‖ * (((∏ j ∈ s, 2 * A j) * PV.radius z ^ (Fintype.card ι - 1)) * d i) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (norm_nonneg _)
      _ = (‖K‖ * PV.radius z ^ (Fintype.card ι - 1)) * ((∏ j ∈ s, 2*A j) * d i) := by ring
      _ ≤ (‖q (y-z.2)‖ * (32*c*(5+D)*16^(Fintype.card ι - 1)*|t-1| * majorant α z)) *
          ((∏ j ∈ s, 2*A j) * d i) :=
        mul_le_mul_of_nonneg_right (scale_coefficient_bound _ ha hb hc hχ q y ht hr)
          (mul_nonneg hrest' (norm_nonneg _))
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hs, variationCost,
          show (32:ℝ)^(Fintype.card ι - 1) = 16^(Fintype.card ι - 1) * 2^(Fintype.card ι - 1)
            by rw [← mul_pow]; norm_num]
        unfold d s
        ring
  · simp [coefficient, hq.support _ hz]

theorem mode_variation (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : LogCutoff χ D) (hq : Profile E q Q) (h : Inputs E ω k a i W A)
    (ht : t ∈ Icc (1/2:ℝ) 2) (h' : Controlled E (t*ω) k a) (hy : y ∈ E) :
    W * ‖mode α c χ q (t*ω) k a y - mode α c χ q ω k a y‖ ≤
      2*variationCost c D t (Fintype.card ι)*Q*(∏ j, A j) * ∫ z, majorant α z ∂strip := by
  classical
  have ht' : 0 < t := by linarith [ht.1]
  have hW := zero_lt_one.trans_le h.positive
  have hQ := hq.nonneg
  obtain ⟨hi,he⟩ := variation_integral ha hb hc ht' hχ hq h h' hy
  rw [← he]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hW.le).trans ?_
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono_ae (hi.norm.const_mul _) ((majorant_integrable ha hb 3).const_mul _) ?_
  filter_upwards [ae_axis 3] with z hr
  let C := variationCost c D t (Fintype.card ι)*(∏ j ∈ Finset.univ.erase i, A j)
  have hV := variationCost_nonneg hc hχ.nonneg t (Fintype.card ι)
  have hC : 0 ≤ C := mul_nonneg hV (Finset.prod_nonneg fun j _ => h.nonneg j)
  have hm := majorant_nonneg α z
  refine (mul_le_mul_of_nonneg_left (variation_single ha hb hc hχ hq h ht hy hr) hW.le).trans ?_
  by_cases hz : y-z.2 ∈ E
  · calc
      _ = C * (‖q (y-z.2)‖ * (W * ‖delta ω (k i) y (a i) z‖) * majorant α z) := by
        unfold C
        ring
      _ ≤ C * (Q * (2 * A i) * majorant α z) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul (hq.bound _) (h.free y hy z hz)
            (by positivity) hQ) hm) hC
      _ = _ := by
        unfold C
        rw [← Finset.prod_erase_mul _ A (Finset.mem_univ i)]
        ring
  · have hp := h.prod_nonneg
    rw [hq.support _ hz, norm_zero]
    simp only [zero_mul, mul_zero]
    positivity

theorem mode_variation_tau [DecidableEq ι] (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : LogCutoff χ D) (hE : IsCompact E) (hq : Profile E q Q) (h : Inputs E ω k a i W A)
    (ht : t ∈ Icc (1/2:ℝ) 2) (h' : Controlled E (t*ω) k a)
    {B : ℝ} (hi : ∀ y ∈ E, ‖a i y‖ ≤ B) :
    tau q (fun y => mode α c χ q (t*ω) k a y - mode α c χ q ω k a y) ≤
      2*variationCost c D t (Fintype.card ι)*Q*(∏ j ∈ Finset.univ.erase i, A j)*
        (∫ z, majorant α z ∂strip)*tau q (a i) := by
  have ht' : 0 < t := by linarith [ht.1]
  have hm := hχ.differentiable.continuous.measurable
  have hv := fun y (hy : y ∈ E) => variation_integral ha hb hc ht' hχ hq h h' hy
  let C := variationCost c D t (Fintype.card ι)*(∏ j ∈ Finset.univ.erase i, A j)
  have hC : 0 ≤ C := mul_nonneg (variationCost_nonneg hc hχ.nonneg _ _)
    (Finset.prod_nonneg fun j _ => h.nonneg j)
  have hh (y : ℝ) (hy : y ∈ E) : ∀ᵐ z ∂strip,
      ‖variation α c χ q ω t k a y z‖ ≤ C *
        (‖q (y-z.2)‖ * (‖a i y‖ + ‖a i (y-z.2)‖) * majorant α z) := by
    filter_upwards [ae_axis 3] with z hr
    exact (variation_single ha hb hc hχ hq h ht hy hr).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (delta_le ..) (norm_nonneg _)) (majorant_nonneg _ _)) hC)
  have h₁ := mode_measurable α c (t*ω) k hm hq.continuous h.measurable
  have h₂ := mode_measurable α c ω k hm hq.continuous h.measurable
  exact (tau_estimate (majorant_integrable ha hb 3) (majorant_measurable α)
    (majorant_nonneg α) hE hq (h.measurable i) hi (h₁.sub h₂) (fun y hy => (hv y hy).1)
    (fun y hy => (hv y hy).2.symm) hC hh).2.trans_eq (by unfold C; ring)

namespace Tuple
variable [DecidableEq ι] {m : ℕ} (T : Tuple ι m)

abbrev rescale (t : ℝ) (ht : t ∈ Icc (1/2:ℝ) 2) :=
  T.vary (t*T.ω) T.χ (mul_nonneg (by linarith [ht.1]) T.scale) T.cutoff T.bound

/-- Here |t-1| is exactly the relative change of scale. -/
theorem scale_free (hχ : LogCutoff T.χ D) (ht : t ∈ Icc (1/2:ℝ) 2) (i : ι) :
    let C := 2*variationCost T.c D t (Fintype.card ι)*T.Q*
        (∏ j ∈ Finset.univ.erase i, Horizontal.A T.ω (T.k j) (T.u j)) * ∫ z, majorant T.α z ∂strip
    (∀ y ∈ domain T.ε, ‖(T.rescale t ht).base y - T.base y‖ ≤
      C * ‖component (domain T.ε) m 0 (T.u i)‖) ∧
    tau T.q (fun y => (T.rescale t ht).base y - T.base y) ≤ C * tau T.q (value 0 (T.u i)) := by
  have h := T.free_inputs i
  have h' : Controlled (domain T.ε) (t*T.ω) T.k (fun j => value 0 (T.u j)) :=
    ⟨i, 1, _, (T.rescale t ht).free_inputs i⟩
  refine ⟨fun _ hy => ?_, ?_⟩
  · have hh := mode_variation T.ha T.hb T.hc hχ T.profile h ht h' hy
    rw [one_mul, T.prod_cost] at hh
    exact hh.trans_eq (by ring)
  · have hh := mode_variation_tau T.ha T.hb T.hc hχ
      (isCompact_iff_compactSpace.mpr inferInstance) T.profile h ht h'
      (fun y _ => value_le 0 (T.u i) y)
    rw [T.erase_cost] at hh
    exact hh

/-- All total-order costs are evaluated at T.ω. -/
theorem scale_total [Nonempty ι] (hχ : LogCutoff T.χ D) (ht : t ∈ Icc (1/2:ℝ) 2) :
    Horizontal.A T.ω (∑ i, T.k i) (T.output - (T.rescale t ht).output) ≤
      (m+1 : ℝ) * (Fintype.card ι + 1 : ℝ)^m *
      (2*variationCost T.c D t (Fintype.card ι)*T.Q*(∏ i, Horizontal.A T.ω (T.k i) (T.u i)) *
        ∫ z, majorant T.α z ∂strip) := by
  have hQ := T.profile.nonneg
  have hC := variationCost_nonneg T.hc hχ.nonneg t (Fintype.card ι)
  have hp : 0 ≤ ∏ i, Horizontal.A T.ω (T.k i) (T.u i) :=
    Finset.prod_nonneg fun _ _ => A_nonneg T.scale _ _
  have hi : 0 ≤ ∫ z, majorant T.α z ∂strip := integral_nonneg (majorant_nonneg _)
  unfold rescale
  refine T.total_difference (by positivity) ?_
  intro r j hj i hf hl y
  have hj' := (mem_distributions.mp hj).trans_le (Nat.le_of_lt_succ r.isLt)
  rw [norm_sub_rev]
  exact mode_variation T.ha T.hb T.hc hχ
    (T.weight.profile ((degree_le j none).trans hj'))
    (jet_inputs T.upper T.scale T.k T.u (fun l => j (some l)) i hf hl) ht
    ((T.rescale t ht).controlled hj') y.property

end Tuple

theorem variationCost_ratio (hω : 0 < ω) (c D ω' : ℝ) (n : ℕ) :
    variationCost c D (ω'/ω) n =
      32*c*(5+D)*32^(n-1)*(|ω'-ω|/ω) := by
  rw [variationCost, div_sub_one hω.ne', abs_div, abs_of_pos hω]

end GsqgSingular.GraphKernel
