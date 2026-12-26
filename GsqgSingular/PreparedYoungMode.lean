/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungTrace

@[expose] public section

/-!
# Holomorphic moving modes, including the zero mode

The Fourier coefficient is the sample of the physical single copy.
Fubini and translation express it in terms of the separated line kernel.
An integrable majorant on the whole product space is independent of
the vertical argument, horizontal frequency and cutoff width.
-/

noncomputable section
open Set Filter MeasureTheory Real Metric
open scoped Topology

namespace GsqgSingular.PreparedYoung
open PeriodicYoung (domain domain_open holomorphic_integral target target_ball target_subset)
open GraphKernel (greenConstant)
open PreparedOld (sample transform)

variable {α d h : ℝ} {Y : ℂ} {f g : Field}

def major (α : ℝ) (f : Field) (x : ℝ) (q : Point) : ℝ :=
  |f q| * envelope α (x-q.1)

abbrev jointMeasure := (volume : Measure ℝ).prod (volume : Measure Point)

theorem major_slice (ha : 1 < α) (hb : α < 2)
    (hi : Integrable f) (x : ℝ) : Integrable (major α f x) := by
  have hc : Continuous (fun q : Point => envelope α (x-q.1)) := by
    unfold envelope GraphKernel.tail
    exact continuous_const.mul
      ((continuous_const.max (continuous_const.sub continuous_fst).norm).rpow_const
        (fun _ => Or.inl (by positivity)))
  refine (hi.abs.mul_const (64*greenConstant α)).mono'
    (hi.abs.aestronglyMeasurable.mul hc.aestronglyMeasurable) (Eventually.of_forall fun q => ?_)
  rw [major,norm_mul,Real.norm_of_nonneg (abs_nonneg _),
    Real.norm_of_nonneg (envelope_pos ha hb _).le]
  exact mul_le_mul_of_nonneg_left (envelope_bound ha hb _) (abs_nonneg _)

theorem major_integrable (ha : 1 < α) (hi : Integrable f) :
    Integrable (Function.uncurry (major α f)) jointMeasure := by
  have hc : Continuous (fun p : ℝ × Point => envelope α (p.1-p.2.1)) := by
    unfold envelope GraphKernel.tail
    exact continuous_const.mul
      ((continuous_const.max (continuous_fst.sub continuous_snd.fst).norm).rpow_const
        (fun _ => Or.inl (by positivity)))
  have hm : AEStronglyMeasurable (Function.uncurry (major α f)) jointMeasure :=
    hi.abs.aemeasurable.comp_snd.aestronglyMeasurable.mul hc.aestronglyMeasurable
  obtain ⟨he,_⟩ := envelope_mass ha
  refine (integrable_prod_iff' hm).mpr ⟨Eventually.of_forall fun q =>
    (he.comp_sub_right q.1).const_mul |f q|,?_⟩
  simp only [Function.uncurry,major,norm_mul]
  simp_rw [integral_const_mul,integral_sub_right_eq_self (fun x => ‖envelope α x‖)]
  exact hi.abs.norm.mul_const _

theorem major_mass (ha : 1 < α) (hi : Integrable f) :
    (∫ x, ∫ q, major α f x q) = size f * massBound α := by
  rw [integral_integral_swap (major_integrable ha hi)]
  simp only [major]
  simp_rw [integral_const_mul,integral_sub_right_eq_self (envelope α)]
  rw [integral_mul_const,(envelope_mass ha).2]
  rfl

theorem stream_major (ha : 1 < α) (hb : α < 2) (d : ℝ)
    (hi : Integrable f) (hy : Y ∈ domain) (x : ℝ) :
    ‖stream α d f Y x‖ ≤ ∫ q, major α f x q := by
  refine norm_integral_le_of_norm_le (major_slice ha hb hi x) ?_
  filter_upwards with q
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (shot_bound ha hb d hy x q) (abs_nonneg _)

theorem stream_integrable (ha : 1 < α) (hb : α < 2) (d : ℝ)
    (hi : Integrable f) (hy : Y ∈ domain) : Integrable (stream α d f Y) :=
  (major_integrable ha hi).integral_prod_left.mono'
    (stream_continuous ha hb d hi hy).aestronglyMeasurable
    (Eventually.of_forall (stream_major ha hb d hi hy))

theorem stream_mass (ha : 1 < α) (hb : α < 2) (d : ℝ)
    (hi : Integrable f) (hy : Y ∈ domain) :
    (∫ x, ‖stream α d f Y x‖) ≤ size f * massBound α :=
  (integral_mono (stream_integrable ha hb d hi hy).norm
    (major_integrable ha hi).integral_prod_left
    (stream_major ha hb d hi hy)).trans_eq (major_mass ha hi)

def osc (ξ x : ℝ) := Complex.exp (-((ξ*x:ℝ):ℂ)*Complex.I)

theorem osc_norm (ξ x : ℝ) : ‖osc ξ x‖ = 1 := by simp [osc,Complex.norm_exp]

theorem osc_sub (ξ x t : ℝ) : osc ξ x = osc ξ t * osc ξ (x-t) := by
  rw [osc,osc,osc,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem osc_integrable {g : ℝ → ℂ} (hi : Integrable g) (ξ : ℝ) :
    Integrable (fun x => osc ξ x * g x) := by
  have hc : Continuous (osc ξ) := by unfold osc; fun_prop
  refine hi.norm.mono' (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul,osc_norm,one_mul]

def mode (α d h : ℝ) (f : Field) (n : ℤ) (Y : ℂ) : ℂ :=
  sample h (stream α d f Y) n

theorem mode_holomorphic (ha : 1 < α) (hb : α < 2) (d h : ℝ)
    (hi : Integrable f) (n : ℤ) : DifferentiableOn ℂ (mode α d h f n) domain := by
  have he : DifferentiableOn ℂ
      (fun Y => ∫ x, osc (h*n) x * stream α d f Y x) domain := by
    refine holomorphic_integral domain_open
      (F:=fun Y x => osc (h*n) x * stream α d f Y x)
      (fun _ hy => osc_integrable (stream_integrable ha hb d hi hy) _)
      (major_integrable ha hi).integral_prod_left ?_ ?_
    · exact Eventually.of_forall fun x => (stream_holomorphic ha hb d hi x).const_mul _
    · filter_upwards with x Y hy
      rw [norm_mul,osc_norm,one_mul]
      exact stream_major ha hb d hi hy x
  exact he.const_mul ((h/(2*π):ℝ):ℂ)

theorem mode_sub (ha : 1 < α) (hb : α < 2) (d h : ℝ)
    (hi : Integrable f) (hj : Integrable g) (n : ℤ) (hy : Y ∈ domain) :
    mode α d h (f-g) n Y = mode α d h f n Y - mode α d h g n Y := by
  unfold mode sample transform
  have hh := integral_sub (osc_integrable (stream_integrable ha hb d hi hy) (h*n))
    (osc_integrable (stream_integrable ha hb d hj hy) (h*n))
  unfold osc at hh
  rw [stream_sub ha hb d hi hj hy,← mul_sub,← hh]
  simp only [Pi.sub_apply,mul_sub]

def density (α d ξ : ℝ) (f : Field) (Y : ℂ) (x : ℝ) (q : Point) : ℂ :=
  osc ξ x * ((f q:ℂ) * shot α d Y x q)

theorem density_joint (ha : 1 < α) (hb : α < 2) (d ξ : ℝ)
    (hi : Integrable f) (hy : Y ∈ domain) :
    Integrable (Function.uncurry (density α d ξ f Y)) jointMeasure := by
  have hc : Continuous (fun p : ℝ × Point => osc ξ p.1) := by unfold osc; fun_prop
  have hm : AEStronglyMeasurable (Function.uncurry (density α d ξ f Y)) jointMeasure :=
    hc.aestronglyMeasurable.mul (hi.ofReal.aemeasurable.comp_snd.aestronglyMeasurable.mul
      (shot_continuous α d hy).aestronglyMeasurable)
  refine (major_integrable ha hi).mono' hm (Eventually.of_forall fun p => ?_)
  simp only [Function.uncurry,density,norm_mul,osc_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (shot_bound ha hb d hy p.1 p.2) (abs_nonneg _)

theorem translated_sample (α d h : ℝ) (f : Field) (n : ℤ) (Y : ℂ) (q : Point) :
    ((h/(2*π):ℝ):ℂ) * (∫ x, density α d (h*n) f Y x q) =
      (f q:ℂ) * osc (h*n) q.1 * sample h (line α d (Y - pin q.2)) n := by
  let F := fun x => osc (h*n) x * line α d (Y - pin q.2) x
  have he : (fun x => density α d (h*n) f Y x q) =
      fun x => ((f q:ℂ) * osc (h*n) q.1) * F (x-q.1) := by
    funext x
    rw [density,shot,osc_sub (h*n) x q.1]
    unfold F
    ring
  rw [he,integral_const_mul,integral_sub_right_eq_self F]
  change _ = _ * (((h/(2*π):ℝ):ℂ) * ∫ x, F x)
  ring

theorem mode_formula (ha : 1 < α) (hb : α < 2) (d h : ℝ)
    (hi : Integrable f) (n : ℤ) (hy : Y ∈ domain) :
    mode α d h f n Y = ∫ q : Point,
      (f q:ℂ) * osc (h*n) q.1 * sample h (line α d (Y - pin q.2)) n := by
  have he : mode α d h f n Y =
      ((h/(2*π):ℝ):ℂ) * ∫ x, ∫ q, density α d (h*n) f Y x q := by
    simp only [mode,sample,transform,stream,density,osc,integral_const_mul]
  rw [he,integral_integral_swap (density_joint ha hb d (h*n) hi hy),← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (translated_sample α d h f n Y))

theorem formula_integrable (ha : 1 < α) (hb : α < 2) (d h : ℝ)
    (hi : Integrable f) (n : ℤ) (hy : Y ∈ domain) :
    Integrable (fun q : Point =>
      (f q:ℂ) * osc (h*n) q.1 * sample h (line α d (Y - pin q.2)) n) :=
  ((density_joint ha hb d (h*n) hi hy).integral_prod_right.const_mul
    ((h/(2*π):ℝ):ℂ)).congr (Eventually.of_forall (translated_sample α d h f n Y))

theorem mode_bound (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hh : 0 ≤ h)
    (hi : Integrable f) (n : ℤ) (hy : Y ∈ domain) :
    ‖mode α d h f n Y‖ ≤ size f * (price α * h * decay c₀ d |h*n|) := by
  rw [mode_formula ha hb d h hi n hy]
  refine (norm_integral_le_of_norm_le
    (hi.abs.mul_const (price α * h * decay c₀ d |h*n|)) ?_).trans_eq ?_
  · filter_upwards with q
    rw [norm_mul,norm_mul,osc_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (sample_line ha hb hd (domain_separated hy (pin_le _)) hh n) (abs_nonneg _)
  · rw [integral_mul_const]; rfl

def jet (i : ℕ) : ℝ := 64^i * i.factorial

theorem jet_pos (i : ℕ) : 0 < jet i := by unfold jet; positivity

theorem tube_deriv {F : ℂ → ℂ} {M : ℝ} (hF : DifferentiableOn ℂ F domain)
    (hM : ∀ Z ∈ domain, ‖F Z‖ ≤ M) (i : ℕ) (hy : Y ∈ target) :
    ‖iteratedDeriv i F Y‖ ≤ M * jet i := by
  have hm := target_ball hy
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i
    (by norm_num : (0:ℝ) < 1/64) (hF.diffContOnCl_ball hm)
    (fun z hz => hM z (hm (sphere_subset_closedBall hz)))
  exact he.trans_eq (by rw [jet,div_pow,one_pow,div_div_eq_mul_div,div_one]; ring)

theorem mode_deriv (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hh : 0 ≤ h)
    (hi : Integrable f) (n : ℤ) (i : ℕ) (hy : Y ∈ target) :
    ‖iteratedDeriv i (mode α d h f n) Y‖ ≤
      size f * (price α * h * decay c₀ d |h*n|) * jet i :=
  tube_deriv (mode_holomorphic ha hb d h hi n)
    (fun _ hz => mode_bound ha hb hd hh hi n hz) i hy

def jets (m : ℕ) : ℝ := ∑ i ∈ Finset.range (m+1), jet i

theorem jets_nonneg (m : ℕ) : 0 ≤ jets m :=
  Finset.sum_nonneg fun i _ => (jet_pos i).le

theorem mode_jets (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hh : 0 ≤ h)
    (hi : Integrable f) (n : ℤ) (m : ℕ) (hy : Y ∈ target) :
    (∑ i ∈ Finset.range (m+1), ‖iteratedDeriv i (mode α d h f n) Y‖) ≤
      size f * (price α * h * decay c₀ d |h*n|) * jets m := by
  rw [jets,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mode_deriv ha hb hd hh hi n i hy

end GsqgSingular.PreparedYoung
