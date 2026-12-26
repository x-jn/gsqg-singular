/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedMajorant

@[expose] public section

/-!
# Uniform spatial moments up to and including the last time
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Real
namespace GsqgSingular.Causal.Observed.EndMap

variable {b P p E K : ℝ} {v : Velocity} {w : Point → Point}

theorem momentBound_integral (hb : 0 < b) (K E p : ℝ) :
    (∫ x in cell, momentBound b K E p x) =
      volume.real cell * (K ^ p + Real.exp (E * p * (Real.log p)^2)) + ∫ x in cell, bill b x := by
  have hc : IntegrableOn (fun _ => K ^ p + Real.exp (E * p * (Real.log p)^2)) cell :=
    integrableOn_const isCompact_Icc.measure_ne_top
  unfold momentBound
  rw [integral_add hc (bill_integrable hb).integrableOn,setIntegral_const,smul_eq_mul]

theorem almost_nonzero : ∀ᵐ x : Point, x ≠ 0 := by
  have h : (volume : Measure Point) {0} = 0 := by
    rw [Measure.volume_eq_prod,show ({0} : Set Point) =
      ({0} : Set ℝ) ×ˢ ({0} : Set ℝ) by rw [singleton_prod_singleton]; rfl,Measure.prod_prod]
    simp
  exact ae_iff.mpr (by simpa using h)

theorem raw_moment {B : Point → ℝ} (hB : IntegrableOn B cell)
    (h : ∀ x ∈ cell, x ≠ 0 → ‖fderiv ℝ w x‖ ^ p ≤ B x) :
    IntegrableOn (fun x => ‖fderiv ℝ w x‖ ^ p) cell ∧
    (∫ x in cell, ‖fderiv ℝ w x‖ ^ p) ≤ ∫ x in cell, B x := by
  have hb : ∀ᵐ x ∂volume.restrict cell, ‖fderiv ℝ w x‖ ^ p ≤ B x := by
    filter_upwards [ae_restrict_mem (show MeasurableSet cell from measurableSet_Icc),
      ae_restrict_of_ae almost_nonzero] with x hx h₀
    exact h _ hx h₀
  have hi : IntegrableOn (fun x => ‖fderiv ℝ w x‖ ^ p) cell := by
    apply hB.mono' (((measurable_fderiv ℝ w).norm.pow_const p).aestronglyMeasurable)
    exact hb.mono fun x hx => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hx
  exact ⟨hi,setIntegral_mono_ae_restrict hi hB hb⟩

theorem uniform_moments (hb : 0 < b) (h : Envelope b P v)
    (hP : 0 < P) (hv : TendstoUniformly v (v P) (𝓝[<] P)) (hp : 0 < p) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 P, IntegrableOn (fun x => ‖fderiv ℝ (v t) x‖ ^ p) cell ∧
      (∫ x in cell, ‖fderiv ℝ (v t) x‖ ^ p) ≤ C := by
  obtain ⟨K,_,E,_,hs⟩ := moments hb h hP hv
  exact ⟨∫ x in cell, momentBound b K E p x,fun t ht =>
    raw_moment (momentBound_integrable hb K E p) (hs p hp t ht)⟩

theorem integral_upper (hb : 0 < b) (hK : 0 < K) (hE : 0 < E) :
    ∀ᶠ p : ℝ in atTop, (∫ x in cell, momentBound b K E p x) ≤
      Real.exp (2 * E * p * (Real.log p)^2) := by
  let V := volume.real cell
  let B := ∫ x in cell, bill b x
  have hV : 0 ≤ V := measureReal_nonneg
  have hB : 0 ≤ B := integral_nonneg fun _ => bill_nonneg _ _
  have hlog := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Real.tendsto_log_atTop).const_mul_atTop hE
  filter_upwards [eventually_ge_atTop (1:ℝ),hlog.eventually_ge_atTop (Real.log K),
    (Real.tendsto_exp_atTop.comp hlog).eventually_ge_atTop (2*V+B)] with p hp h₁ h₂
  change Real.log K ≤ E * (Real.log p)^2 at h₁
  change 2*V+B ≤ Real.exp (E * (Real.log p)^2) at h₂
  let R := Real.exp (E * p * (Real.log p)^2)
  have hR : 1 ≤ R := Real.one_le_exp_iff.mpr
    (mul_nonneg (mul_nonneg hE.le (zero_le_one.trans hp)) (sq_nonneg _))
  have hR' := zero_le_one.trans hR
  have hK' : K ^ p ≤ R := by
    rw [Real.rpow_def_of_pos hK]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hp)).trans_eq (by ring))
  have hC : 2*V+B ≤ R := h₂.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hE.le hp) (sq_nonneg _)))
  rw [momentBound_integral hb]
  calc
    _ ≤ (2*V+B)*R := by
      change V * (K ^ p + R) + B ≤ _
      linarith only [mul_le_mul_of_nonneg_left hK' hV,le_mul_of_one_le_right hB hR]
    _ ≤ R*R := mul_le_mul_of_nonneg_right hC hR'
    _ = _ := by unfold R; rw [← Real.exp_add]; congr 1; ring

theorem large_moments (hb : 0 < b) (h : Envelope b P v)
    (hP : 0 < P) (hv : TendstoUniformly v (v P) (𝓝[<] P)) :
    ∃ C > 0, ∀ᶠ p : ℝ in atTop, ∀ t ∈ Icc 0 P,
      (∫ x in cell, ‖fderiv ℝ (v t) x‖ ^ p) ^ p⁻¹ ≤ Real.exp (C * (Real.log p)^2) := by
  obtain ⟨K,hK,E,hE,hs⟩ := moments hb h hP hv
  refine ⟨2*E,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),integral_upper hb hK hE] with p hp hu
  intro t ht
  have hi := (raw_moment (momentBound_integrable hb K E p) (hs p hp t ht)).2
  have hn : 0 ≤ ∫ x in cell, ‖fderiv ℝ (v t) x‖ ^ p :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  refine (Real.rpow_le_rpow hn (hi.trans hu) (inv_pos.mpr hp).le).trans_eq ?_
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  congr 1
  field_simp

end GsqgSingular.Causal.Observed.EndMap

namespace GsqgSingular.Causal.Observed.Diagonal

open EndMap

variable {α b P p M : ℝ} {A B : ℝ → ℝ} {f z : Field} {χ : Path} {v : Velocity}

theorem History.uniform_moments (h : History α b P f χ v z M A B) (hb : 0 < b) (hp : 0 < p) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 P, IntegrableOn (fun x => ‖fderiv ℝ (v t) x‖ ^ p) cell ∧
      (∫ x in cell, ‖fderiv ℝ (v t) x‖ ^ p) ≤ C :=
  EndMap.uniform_moments hb h.2.2.2.2.2.2.1 h.1.blowup.2.1 h.1.velocity.2.2.2.2.2.2.1 hp

theorem History.large_moments (h : History α b P f χ v z M A B) (hb : 0 < b) :
    ∃ C > 0, ∀ᶠ p : ℝ in atTop, ∀ t ∈ Icc 0 P,
      (∫ x in cell, ‖fderiv ℝ (v t) x‖ ^ p) ^ p⁻¹ ≤ Real.exp (C * (Real.log p)^2) :=
  EndMap.large_moments hb h.2.2.2.2.2.2.1 h.1.blowup.2.1 h.1.velocity.2.2.2.2.2.2.1

end GsqgSingular.Causal.Observed.Diagonal
