/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyIntegrable

@[expose] public section

/-!
# One common time interval and a finite-order jump

The comparison profile may have just seven continuous spatial
derivatives at each time. Only the time derivative and residual
through spatial order six are used.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.GlobalEnergy
open UniformDecay FourierDeriv

theorem finite_trace {δ : ℝ} {q a b : Field} (hδ : 0 < δ)
    (hq : SmoothPeriodic q) (ha : FinReg 6 a) (hb : FinReg 6 b) :
    size δ (q - b) ≤ size δ (q - a) + size δ (b - a) := by
  have hq' := Approx.const hq 6
  have ha' := Mollifier.approx ha
  have hb' := Mollifier.approx hb
  exact le_of_tendsto_of_tendsto ((hq'.sub hb').size_limit δ)
    (((hq'.sub ha').size_limit δ).add ((hb'.sub ha').size_limit δ))
    (Eventually.of_forall fun l => trace_le hδ hq (ha'.uniform.1 l) (hb'.uniform.1 l))

variable {S s t κ α a D H B : ℝ} {d : ℝ → ℝ} {q G p r χ : Path} {X : Velocity}

theorem finite_slope
    (hα : 1 < α) (hu : α < 2) (ha : 0 ≤ a) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hq : Regular S q) (hG : FiniteTime.ClassicalPath S G p)
    (ht : t ∈ Ioo 0 S) (hd : HasDerivAt d s t) (hδ : 0 < d t) (h₁ : d t ≤ 1)
    (hr : FinReg 6 (r t)) (hχ : Cut.Valid D (χ t))
    (hv : ContDiff ℝ ∞ (X t) ∧ Periodic (X t) ∧ divergence (X t) = 0)
    (hm : ∀ i, Margin (d t) (exterior (d t) (X t) i) (q t - G t) H)
    (hb : SupBound (d t) 7 (G t) B)
    (htr : ∀ x, time S q t x + fderiv ℝ (q t) x (active α a (X t) (q t) x) = 0)
    (hres : ∀ x, p t x + fderiv ℝ (G t) x
      (Cut.modelVelocity α a (X t) (χ t) (q t) (G t) x) = r t x) :
    ∃ v, HasDerivAt (fun u => energy (d u) (q u - G u)) v t ∧
      v ≤ 2 * (growth (factor α a (d t)) (Cut.constant α D) H
        (16 * size (d t) (q t - G t)) B + 5 * |s / d t|) * energy (d t) (q t - G t) +
          2 * size (d t) (r t) * size (d t) (q t - G t) := by
  have ht' := Ioo_subset_Icc_self ht
  have he := (FiniteTime.ClassicalPath.of_regular hq).sub hG
  have hs := FiniteSpatial.spatial hα hu ha hδ h₁ hH hB hχ hv.1 hv.2.1 hv.2.2
    (hq.slice ht') (hG.1 _ ht') hr hm hb
  rw [FiniteSpatial.response_eq htr hres] at hs
  unfold FiniteSpatial.flux FiniteSpatial.majorant at hs
  obtain ⟨v,hv',hv''⟩ := FiniteTime.energy_slope he ht hd hδ
  simp only [Pi.sub_apply] at hv''
  exact ⟨v,hv',by linarith only [hs,hv'']⟩


/-- An integrable upper bound R for the instantaneous residual norm suffices. -/
theorem finite_comparison {R : ℝ → ℝ}
    (hα : 1 < α) (hu : α < 2) (ha : 0 ≤ a)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (hq : Regular S q) (hG : FiniteTime.ClassicalPath S G p)
    (hd : ContinuousOn d (Icc 0 S)) (hδ : ∀ t ∈ Icc 0 S, 0 < d t)
    (h₁ : ∀ t ∈ Ioo 0 S, d t ≤ 1)
    (hrc : IntegrableOn R (Icc 0 S))
    (hrb : ∀ t ∈ Icc 0 S, size (d t) (r t) ≤ R t)
    (hr : ∀ t ∈ Ioo 0 S, FinReg 6 (r t))
    (hχ : ∀ t ∈ Ioo 0 S, Cut.Valid D (χ t))
    (hv : ∀ t ∈ Ioo 0 S, ContDiff ℝ ∞ (X t) ∧ Periodic (X t) ∧ divergence (X t) = 0)
    (hm : ∀ t ∈ Ioo 0 S, ∀ i, Margin (d t) (exterior (d t) (X t) i) (q t - G t) H)
    (hb : ∀ t ∈ Ioo 0 S, SupBound (d t) 7 (G t) B)
    (htr : ∀ t ∈ Ioo 0 S, ∀ x,
      time S q t x + fderiv ℝ (q t) x (active α a (X t) (q t) x) = 0)
    (hres : ∀ t ∈ Ioo 0 S, ∀ x,
      p t x + fderiv ℝ (G t) x (Cut.modelVelocity α a (X t) (χ t) (q t) (G t) x) = r t x)
    (hg : ∀ t ∈ Ioo 0 S, ∃ s, HasDerivAt d s t ∧
      growth (factor α a (d t)) (Cut.constant α D) H 16 B + 5 * |s / d t| ≤ κ)
    (hsmall : (size (d 0) (q 0 - G 0) + ∫ t in (0 : ℝ)..S, R t) *
      Real.exp (κ * S) < 1) (ht : t ∈ Icc 0 S) :
    size (d t) (q t - G t) ≤ (size (d 0) (q 0 - G 0) +
      ∫ t in (0 : ℝ)..S, R t) * Real.exp (κ * S) := by
  have he := (FiniteTime.ClassicalPath.of_regular hq).sub hG
  refine bootstrap_integrable (F := fun x => energy (d x) (q x - G x)) (b := R)
    hκ (FiniteTime.energy_continuous he hd hδ) hrc (fun x _ => energy_nonneg _ _)
    (fun x hx => (size_nonneg _ _).trans (hrb x hx)) ?_ hsmall ht
  intro u hu' hs
  have hδ' := hδ u (Ioo_subset_Icc_self hu')
  obtain ⟨s,hs',hg'⟩ := hg u hu'
  obtain ⟨v,hv',hv''⟩ := finite_slope (X := X) (χ := χ) (r := r)
    hα hu ha hH hB hq hG hu' hs' hδ' (h₁ u hu') (hr u hu') (hχ u hu')
    (hv u hu') (hm u hu') (hb u hu') (htr u hu') (hres u hu')
  have hR := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hrb u (Ioo_subset_Icc_self hu')) zero_le_two)
    (size_nonneg (d u) (q u - G u))
  refine ⟨v,hv',hv''.trans (add_le_add ?_ hR)⟩
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg _ _)
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply le_trans _ hg'
  have hν : 0 ≤ factor α a (d u) := mul_nonneg ha (Real.rpow_nonneg hδ'.le _)
  have hC : 0 ≤ Cut.constant α D :=
    zero_le_two.trans ((opConstant_ge hα).trans (le_max_left _ _))
  have hb' : 16 * size (d u) (q u - G u) ≤ 16 := mul_le_of_le_one_right (by norm_num) hs
  unfold growth
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hb' le_rfl)
        (mul_nonneg hν hC))) (by norm_num)) (Nat.cast_nonneg _)) le_rfl

end GsqgSingular.GlobalEnergy
