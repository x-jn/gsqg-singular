/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PeriodicYoungTrace

@[expose] public section

/-!
# An exterior mode for arbitrary integrable source data

The defining integral is over physical source coordinates on a compact
strip of height δ/4. All harmonics, including zero, use the same
continuous kernel and the same constants.
-/

noncomputable section
open Set Real MeasureTheory Filter Metric
open scoped Topology
namespace GsqgSingular.PeriodicYoung

variable {α δ : ℝ} {Y : ℂ} {f g : Field} {q : Point}

def source (δ : ℝ) := Icc (-π,-(δ/8)) (π,δ/8)

theorem source_measurable (δ : ℝ) : MeasurableSet (source δ) := measurableSet_Icc

theorem source_horizontal (hq : q ∈ source δ) : |q.1| ≤ π :=
  abs_le.mpr ⟨hq.1.1,hq.2.1⟩

theorem source_vertical (hq : q ∈ source δ) : |q.2| ≤ δ/8 :=
  abs_le.mpr ⟨hq.1.2,hq.2.2⟩

theorem source_subset (hd : δ ≤ 1) : source δ ⊆ cell := by
  intro q hq
  have h := abs_le.mp ((source_vertical hq).trans (by linarith [two_le_pi] : δ/8 ≤ π))
  exact ⟨⟨hq.1.1,h.1⟩,⟨hq.2.1,h.2⟩⟩

theorem source_area (hδ : 0 < δ) : volume.real (source δ) = π/2*δ := by
  rw [measureReal_def,source,Icc_prod_eq,Measure.volume_eq_prod,Measure.prod_prod,
    Real.volume_Icc,Real.volume_Icc,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith [pi_pos]),
    ENNReal.toReal_ofReal (by linarith)]
  ring

def modeDensity (α δ : ℝ) (f : Field) (n : ℤ) (Y : ℂ) (q : Point) :=
  (f q : ℂ) * Riesz.wave n q.1 * lineKernel α δ n q.2 Y

def mode (α δ : ℝ) (f : Field) (n : ℤ) (Y : ℂ) :=
  (δ^2)⁻¹ • ∫ q in source δ, modeDensity α δ f n Y q

def decay (δ : ℝ) (n : ℤ) := exp (-(δ*|(n:ℝ)|)/8)

def size (δ : ℝ) (f : Field) := ∫ q in source δ, ‖f q‖

def price (α δ : ℝ) := (δ^2)⁻¹ * Riesz.complexConstant α * δ^(-α)

theorem size_nonneg (δ : ℝ) (f : Field) : 0 ≤ size δ f :=
  integral_nonneg fun _ => norm_nonneg _

theorem price_pos (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) : 0 < price α δ := by
  have h := Riesz.complexConstant_pos ha hb
  unfold price
  positivity

theorem modeDensity_bound (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (f : Field) (n : ℤ) (hy : Y ∈ domain) (hq : q ∈ source δ) :
    ‖modeDensity α δ f n Y q‖ ≤
      ‖f q‖ * (decay δ n * (Riesz.complexConstant α * δ^(-α))) := by
  rw [modeDensity,norm_mul,norm_mul,Complex.norm_real,Riesz.wave_norm,mul_one]
  exact mul_le_mul_of_nonneg_left (lineKernel_bound ha hb hδ hd n (source_vertical hq) hy)
    (norm_nonneg _)

theorem modeDensity_integrable (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hi : IntegrableOn f (source δ)) (n : ℤ) (hy : Y ∈ domain) :
    IntegrableOn (modeDensity α δ f n Y) (source δ) := by
  have hw : Continuous (fun q : Point => Riesz.wave n q.1) := by unfold Riesz.wave; fun_prop
  have hc : ContinuousOn (fun q : Point => lineKernel α δ n q.2 Y) (source δ) :=
    (lineKernel_continuous ha hb hδ hd n hy).comp continuous_snd.continuousOn
      (fun _ hq => abs_le.mp (source_vertical hq))
  refine (hi.norm.mul_const (decay δ n * (Riesz.complexConstant α * δ^(-α)))).mono'
    ((hi.ofReal.aestronglyMeasurable.mul hw.aestronglyMeasurable).mul
      (hc.aestronglyMeasurable (source_measurable _))) ?_
  filter_upwards [ae_restrict_mem (source_measurable _)] with q hq
  exact modeDensity_bound ha hb hδ hd f n hy hq

theorem mode_holomorphic (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hi : IntegrableOn f (source δ)) (n : ℤ) : DifferentiableOn ℂ (mode α δ f n) domain := by
  have h : DifferentiableOn ℂ
      (fun Y => ∫ q in source δ, modeDensity α δ f n Y q) domain := by
    refine holomorphic_integral domain_open (F:=modeDensity α δ f n)
      (fun _ hy => modeDensity_integrable ha hb hδ hd hi n hy)
      (hi.norm.mul_const (decay δ n * (Riesz.complexConstant α * δ^(-α)))) ?_ ?_
    · filter_upwards [ae_restrict_mem (source_measurable _)] with q hq
      exact (lineKernel_holomorphic ha hb hδ hd n (source_vertical hq)).const_mul _
    · filter_upwards [ae_restrict_mem (source_measurable _)] with q hq Y hy
      exact modeDensity_bound ha hb hδ hd f n hy hq
  unfold mode
  simpa only [Complex.real_smul] using! h.const_mul (((δ^2)⁻¹:ℝ):ℂ)

theorem mode_bound (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hi : IntegrableOn f (source δ)) (n : ℤ) (hy : Y ∈ domain) :
    ‖mode α δ f n Y‖ ≤ price α δ * size δ f * decay δ n := by
  rw [mode,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (δ^2)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
    (hi.norm.mul_const (decay δ n * (Riesz.complexConstant α * δ^(-α)))) ?_)
      (by positivity : 0 ≤ (δ^2)⁻¹)).trans_eq ?_
  · filter_upwards [ae_restrict_mem (source_measurable _)] with q hq
    exact modeDensity_bound ha hb hδ hd f n hy hq
  · rw [integral_mul_const,size,price]
    ring

theorem mode_deriv_bound (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hi : IntegrableOn f (source δ)) (n : ℤ) (hy : Y ∈ target) :
    ‖mode α δ f n Y‖ + ‖deriv (mode α δ f n) Y‖ ≤
      65 * price α δ * size δ f * decay δ n := by
  have ht := target_ball hy
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1/64)
    ((mode_holomorphic ha hb hδ hd hi n).diffContOnCl_ball ht)
    (fun _ hz => mode_bound ha hb hδ hd hi n (ht (sphere_subset_closedBall hz)))
  exact (add_le_add (mode_bound ha hb hδ hd hi n (target_subset hy)) h).trans_eq (by ring)

theorem mode_sub (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hi : IntegrableOn f (source δ)) (hj : IntegrableOn g (source δ)) (n : ℤ)
    (hy : Y ∈ domain) : mode α δ (f-g) n =ᶠ[𝓝 Y] mode α δ f n - mode α δ g n := by
  filter_upwards [domain_open.mem_nhds hy] with Z hz
  rw [Pi.sub_apply,mode,mode,mode,← smul_sub,← integral_sub
    (modeDensity_integrable ha hb hδ hd hi n hz)
    (modeDensity_integrable ha hb hδ hd hj n hz)]
  simp only [modeDensity,Pi.sub_apply,Complex.ofReal_sub,sub_mul]

end GsqgSingular.PeriodicYoung
