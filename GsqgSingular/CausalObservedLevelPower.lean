/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedLevels

@[expose] public section

/-!
# The corresponding lower bound for every sufficiently large moment

Here the constants four in the double exponential and one over
thirty-two in the quadratic logarithmic exponent are independent
of the chosen lifespan. The thresholds may depend on that lifespan.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real
namespace GsqgSingular.Causal.Observed.EndMap

open Terminal

variable {α b P p M t : ℝ} {A B : ℝ → ℝ} {f z : Field} {χ : Path} {v : Velocity}
  {V : Point → Point} {Z : Field} {l : ℝ}

theorem rotation_measure (V : Point → Point) (l : ℝ) :
    volume.real {x ∈ cell | 2*l < rotation V x} ≤ volume.real {x ∈ cell | l < ‖fderiv ℝ V x‖} := by
  refine measureReal_mono ?_ (measure_ne_top_of_subset (fun _ hx => hx.1)
    (show volume cell ≠ ⊤ from isCompact_Icc.measure_ne_top))
  intro x hx
  refine ⟨hx.1,?_⟩
  have he : |rotation V x| ≤ 2 * ‖fderiv ℝ V x‖ := Shear.curl_le _
  linarith only [he,hx.2,le_abs_self (rotation V x)]

theorem rotation_power (hp : 0 < p)
    (h : IntegrableOn (fun x => ‖fderiv ℝ V x‖ ^ p) cell) :
    IntegrableOn (fun x => |rotation V x| ^ p) cell ∧
    (∫ x in cell, |rotation V x| ^ p) ^ p⁻¹ ≤ 2 * (∫ x in cell, ‖fderiv ℝ V x‖ ^ p) ^ p⁻¹ := by
  have hm : Measurable (rotation V) :=
    Shear.continuous_curl.measurable.comp (measurable_fderiv ℝ V)
  have hw (x) : |rotation V x| ^ p ≤ 2 ^ p * ‖fderiv ℝ V x‖ ^ p := by
    rw [← Real.mul_rpow zero_le_two (norm_nonneg _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (Shear.curl_le _) hp.le
  have hi : IntegrableOn (fun x => |rotation V x| ^ p) cell := by
    refine (h.const_mul (2^p)).mono' (hm.norm.pow_const p).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hw _
  refine ⟨hi,?_⟩
  have he := setIntegral_mono_on hi (h.const_mul (2^p)) measurableSet_Icc (fun x _ => hw x)
  rw [integral_const_mul] at he
  refine (Real.rpow_le_rpow (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) p)) he
    (inv_pos.mpr hp).le).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two p)
    (integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) p)),
    ← Real.rpow_mul zero_le_two,mul_inv_cancel₀ hp.ne',Real.rpow_one]

theorem scalar_power_low_scaled {c : ℝ} (hp : 0 < p) (hl : 0 < l) (hm : Measurable Z)
    (hi : IntegrableOn (fun x => |Z x| ^ p) cell)
    (h : Real.exp (c*p) ≤ volume.real {x ∈ cell | 2*l < Z x}) :
    Real.exp c * l ≤ (∫ x in cell, |Z x| ^ p) ^ p⁻¹ := by
  let F := {x ∈ cell | 2*l < Z x}
  have hF : MeasurableSet F := measurableSet_Icc.inter (measurableSet_lt measurable_const hm)
  have hs : F ⊆ cell := fun _ h => h.1
  have hf : volume F ≠ ⊤ := measure_ne_top_of_subset hs isCompact_Icc.measure_ne_top
  have h' : Real.exp (c*p) * l ^ p ≤ ∫ x in cell, |Z x| ^ p := by
    calc
      _ ≤ volume.real F * l ^ p := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hl.le _)
      _ = ∫ _x in F, l ^ p := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ ∫ x in F, |Z x| ^ p := by
        refine setIntegral_mono_on (integrableOn_const hf) (hi.mono_set hs) hF ?_
        intro x hx
        exact Real.rpow_le_rpow hl.le
          (show l ≤ |Z x| by linarith only [hx.2,hl,le_abs_self (Z x)]) hp.le
      _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall fun _ =>
        Real.rpow_nonneg (abs_nonneg _) p) (Eventually.of_forall fun _ hx => hs hx)
  have hp' := (Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le
    (Real.rpow_nonneg hl.le p)) h' (inv_pos.mpr hp).le)
  rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hl.le p),
    ← Real.rpow_mul hl.le,mul_inv_cancel₀ hp.ne',Real.rpow_one,
    Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,mul_assoc c,mul_inv_cancel₀ hp.ne',mul_one] at hp'
  exact hp'

theorem scalar_power_low (hp : 0 < p) (hl : 0 < l) (hm : Measurable Z)
    (hi : IntegrableOn (fun x => |Z x| ^ p) cell)
    (h : Real.exp (-p) ≤ volume.real {x ∈ cell | 2*l < Z x}) :
    Real.exp (-1) * l ≤ (∫ x in cell, |Z x| ^ p) ^ p⁻¹ := by
  exact scalar_power_low_scaled (c := -1) hp hl hm hi (by rwa [neg_one_mul])

theorem lower_moments (hb : 0 < b) (h : Envelope b P v)
    (hP : 0 < P) (hv : TendstoUniformly v (v P) (𝓝[<] P)) (hz : Lower b P v) :
    ∀ᶠ p : ℝ in atTop, Real.exp ((Real.log p)^2 / 32) ≤
      (∫ x in cell, |rotation (v P) x| ^ p) ^ p⁻¹ := by
  let L := fun p : ℝ => Real.exp ((Real.log p)^2 / 16)
  have hL : Tendsto L atTop atTop := Real.tendsto_exp_atTop.comp
    (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Real.tendsto_log_atTop).atTop_div_const
      (by norm_num : (0:ℝ) < 16))
  filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 6,
    hL.eventually (lower_distribution hb h hP hv hz)] with p hp hp' he
  obtain ⟨_,hi⟩ := uniform_moments hb h hP hv hp
  have hZ := (rotation_power hp (hi P (right_mem_Icc.mpr hP.le)).1).1
  have hl : 4*√(Real.log (L p)) = Real.log p := by
    unfold L
    rw [Real.log_exp,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (by linarith : 0 ≤ Real.log p),
      show √(16:ℝ) = 4 by rw [show (16:ℝ) = 4^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    ring
  rw [hl,Real.exp_log hp] at he
  refine le_trans ?_ (scalar_power_low hp (show 0 < L p from Real.exp_pos _)
    (Shear.continuous_curl.measurable.comp (measurable_fderiv ℝ (v P))) hZ he)
  unfold L
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith only [hp']

end GsqgSingular.Causal.Observed.EndMap

namespace GsqgSingular.Causal.Observed.Diagonal

open EndMap Terminal

variable {α b P p M t : ℝ} {A B : ℝ → ℝ} {f z : Field} {χ : Path} {v : Velocity}

theorem History.distribution (h : History α b P f χ v z M A B) (hb : 0 < b) :
    ∃ c > 0, ∀ᶠ l : ℝ in atTop,
      Real.exp (-Real.exp (4 * √(Real.log l))) ≤ volume.real {x ∈ cell | 2*l < rotation (v P) x} ∧
      volume.real {x ∈ cell | 2*l < rotation (v P) x} ≤
        volume.real {x ∈ cell | l < ‖fderiv ℝ (v P) x‖} ∧
      ∀ t ∈ Icc 0 P, volume.real {x ∈ cell | l < ‖fderiv ℝ (v t) x‖} ≤
        Real.exp (-Real.exp (c * √(Real.log l))) := by
  obtain ⟨c,hc,hu⟩ := h.upper_distribution hb
  have hl := lower_distribution hb h.2.2.2.2.2.2.1 h.1.blowup.2.1 h.1.velocity.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.1
  exact ⟨c,hc,(hl.and hu).mono fun l h => ⟨h.1,rotation_measure _ _,h.2⟩⟩

theorem History.rotation_moment (h : History α b P f χ v z M A B) (hb : 0 < b)
    (hp : 0 < p) (ht : t ∈ Icc 0 P) :
    IntegrableOn (fun x => |rotation (v t) x| ^ p) cell ∧
    (∫ x in cell, |rotation (v t) x| ^ p) ^ p⁻¹ ≤
      2 * (∫ x in cell, ‖fderiv ℝ (v t) x‖ ^ p) ^ p⁻¹ := by
  obtain ⟨_,hi⟩ := h.uniform_moments hb hp
  exact rotation_power hp (hi t ht).1

theorem History.moment_growth (h : History α b P f χ v z M A B) (hb : 0 < b) :
    ∃ C > 0, ∀ᶠ p : ℝ in atTop,
      Real.exp ((Real.log p)^2 / 32) ≤ (∫ x in cell, |rotation (v P) x| ^ p) ^ p⁻¹ ∧
      (∫ x in cell, |rotation (v P) x| ^ p) ^ p⁻¹ ≤
        2 * (∫ x in cell, ‖fderiv ℝ (v P) x‖ ^ p) ^ p⁻¹ ∧
      ∀ t ∈ Icc 0 P, (∫ x in cell, ‖fderiv ℝ (v t) x‖ ^ p) ^ p⁻¹ ≤
        Real.exp (C * (Real.log p)^2) := by
  obtain ⟨C,hC,hu⟩ := h.large_moments hb
  have hP := h.1.blowup.2.1
  have hl := lower_moments hb h.2.2.2.2.2.2.1 hP h.1.velocity.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.1
  refine ⟨C,hC,?_⟩
  filter_upwards [hl,hu,eventually_gt_atTop 0] with p h₁ h₂ hp
  exact ⟨h₁,(h.rotation_moment hb hp (right_mem_Icc.mpr hP.le)).2,h₂⟩

end GsqgSingular.Causal.Observed.Diagonal
