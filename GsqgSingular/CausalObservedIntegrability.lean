/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedTails

@[expose] public section

/-!
# A spatial integrability threshold at the terminal time

Use the family exp(exp((log⁺ s)^σ)). For both the velocity gradient
and minus curl the threshold in σ is 1/2. The small-exponent side
has a common integrable majorant on the closed time interval. The
large-exponent side uses only a positive tail of the signed rotation.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real
namespace GsqgSingular.Causal.Observed.EndMap

open Scales Terminal

variable {b P s c x y C : ℝ} {v : Velocity} {i : ℕ}

def probe (s x : ℝ) := Real.exp (Real.exp ((Real.log (max 1 x)) ^ s))

theorem probe_pos (s x : ℝ) : 0 < probe s x := Real.exp_pos _

theorem probe_mono (hs : 0 < s) : Monotone (probe s) := by
  intro x y h
  exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr
    (Real.rpow_le_rpow (Real.log_nonneg (le_max_left _ _))
      (Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) (max_le_max le_rfl h)) hs.le))

theorem probe_continuous (hs : 0 < s) : Continuous (probe s) := by
  have h : Continuous (fun x : ℝ => Real.log (max 1 x)) :=
    (continuous_const.max continuous_id).log
      (fun x => (zero_lt_one.trans_le (le_max_left (1:ℝ) x)).ne')
  exact (h.rpow_const (fun _ => Or.inr hs.le)).rexp.rexp

theorem probe_cost (b : ℝ) (hc : 0 < c) (hs : 0 < s) (hs' : s < 1/2) :
    ∀ᶠ l : ℝ in atTop, 1 ≤ l ∧ ∀ i : ℕ,
      64 * w b i ≤ Real.exp (-Real.exp (c * √(Real.log l))) →
      probe s l ≤ (tube b i)⁻¹ := by
  have h := ((tendsto_rpow_atTop (sub_pos.mpr hs')).comp Real.tendsto_log_atTop).const_mul_atTop hc
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    h.eventually_ge_atTop 2] with l hl hl' hh
  change 1 ≤ Real.log l at hl'
  change 2 ≤ c * (Real.log l) ^ ((1:ℝ)/2-s) at hh
  refine ⟨hl,?_⟩
  intro i hi
  have hlog := zero_lt_one.trans_le hl'
  have hpow := Real.one_le_rpow hl' hs.le
  have hh' : 2 * Real.log l ^ s ≤ c * √(Real.log l) := by
    apply (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hlog.le s)).trans_eq
    rw [Real.sqrt_eq_rpow,mul_assoc,← Real.rpow_add hlog,sub_add_cancel]
  have he : 2 * Real.exp (Real.log l ^ s) ≤ Real.exp (c * √(Real.log l)) := by
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
      Real.log_mul two_ne_zero (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
    linarith only [hpow,hh',Real.log_le_sub_one_of_pos zero_lt_two]
  have hw : w b i ≤ Real.exp (-Real.exp (c * √(Real.log l))) :=
    (le_mul_of_one_le_left (w_pos b i).le (by norm_num : (1:ℝ) ≤ 64)).trans hi
  rw [w,Real.exp_le_exp] at hw
  rw [probe,max_eq_right hl,tube,← Real.exp_neg,Real.exp_le_exp]
  linarith only [hw,he]

theorem probe_domination (hb : 0 < b) (h : Envelope b P v)
    (hP : 0 < P) (hv : TendstoUniformly v (v P) (𝓝[<] P)) (hs : 0 < s) (hs' : s < 1/2) :
    ∃ F : Point → ℝ, IntegrableOn F cell ∧
      ∀ t ∈ Icc 0 P, ∀ x ∈ cell, x ≠ 0 → probe s (2 * ‖fderiv ℝ (v t) x‖) ≤ F x := by
  obtain ⟨A,hA,D,hD,hc⟩ := closed_cost h hP hv
  obtain ⟨c,hc',ht⟩ := area_above hb (mul_pos zero_lt_two hA) hD
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hc.and ht)
  obtain ⟨l,hl⟩ := eventually_atTop.mp (probe_cost b hc' hs hs')
  let B := max l (2 * control b A D k)
  refine ⟨fun x => probe s B + bill b x,?_,?_⟩
  · exact (integrableOn_const (C := probe s B) (show volume cell ≠ ⊤ from
      isCompact_Icc.measure_ne_top)).add (bill_integrable hb).integrableOn
  intro t hT x hx hx'
  rcases le_or_gt (2 * ‖fderiv ℝ (v t) x‖) B with hu|hu
  · exact (probe_mono hs hu).trans (le_add_of_nonneg_right (bill_nonneg b x))
  have h₀ := hl _ ((le_max_left _ _).trans hu.le)
  have h₂ := (mul_lt_mul_iff_right₀ zero_lt_two).mp ((le_max_right _ _).trans_lt hu)
  obtain ⟨i,hi,hi'⟩ := strict_crossing hb hA hD ((control_mono hb hA hD (Nat.zero_le k)).trans_lt h₂)
  have hki : k ≤ i := by
    by_contra! hn
    exact h₂.not_ge (hi'.trans (control_mono hb hA hD hn))
  have hei : x ∈ exceptional b i := by
    by_contra hn
    exact hi.not_ge (((hk i hki).1 t hT).gradient hA x hx (outside hn))
  have hcost := (hk i hki).2 _ h₀.1 (by
    rw [control,mul_assoc]
    exact mul_le_mul_of_nonneg_left hi' zero_le_two)
  exact ((h₀.2 i hcost).trans (bill_le hb hx' hei)).trans (le_add_of_nonneg_left (probe_pos _ _).le)


theorem probe_growth (hs : 1/2 ≤ s) (B C : ℝ) :
    ∀ᶠ l : ℝ in atTop, 0 < l ∧ B < tailLevel C (27/40) l * probe s l := by
  have htop := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have hscale := Real.tendsto_exp_atTop.comp
    (htop.const_mul_atTop (show (0:ℝ) < 13/40 by norm_num))
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hscale.eventually_ge_atTop (C+|B|)] with l hl hl' hh
  have hpow : √(Real.log l) ≤ (Real.log l)^s := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hl' hs
  change C+|B| ≤ Real.exp (13/40 * √(Real.log l)) at hh
  have h₁ := mul_le_mul_of_nonneg_left hh (Real.exp_pos (27/40 * √(Real.log l))).le
  rw [← Real.exp_add,show 27/40 * √(Real.log l) + 13/40 * √(Real.log l) =
    √(Real.log l) by ring] at h₁
  have h₂ := le_mul_of_one_le_left (abs_nonneg B)
    (Real.one_le_exp (show 0 ≤ 27/40 * √(Real.log l) by positivity))
  have h₃ : B ≤ -C * Real.exp (27/40 * √(Real.log l)) + Real.exp ((Real.log l)^s) := by
    linarith only [h₁,h₂,le_abs_self B,Real.exp_le_exp.mpr hpow]
  refine ⟨zero_lt_one.trans_le hl,?_⟩
  rw [tailLevel,probe,max_eq_right hl,← Real.exp_add]
  exact (lt_of_lt_of_le (lt_add_one B) (Real.add_one_le_exp B)).trans_le (Real.exp_le_exp.mpr h₃)

theorem probe_failure (hs : 1/2 ≤ s) {V : Point → Point} {g : Field}
    (hg : ∀ x, rotation V x ≤ 2*g x)
    (h : ∀ᶠ l : ℝ in atTop, tailLevel C (27/40) l ≤ volume.real {x ∈ cell | 2*l < rotation V x}) :
    ¬ IntegrableOn (fun x => probe s (g x)) cell := by
  intro hi
  let B := ∫ x in cell, probe s (g x)
  obtain ⟨l,hl,_,hlt⟩ := (h.and (probe_growth hs B C)).exists
  let F := {x ∈ cell | 2*l < rotation V x}
  have hm : Measurable (rotation V) :=
    Shear.continuous_curl.measurable.comp (measurable_fderiv ℝ V)
  have hF : MeasurableSet F := measurableSet_Icc.inter (measurableSet_lt measurable_const hm)
  have hsub : F ⊆ cell := fun _ h => h.1
  have hf : volume F ≠ ⊤ := measure_ne_top_of_subset hsub isCompact_Icc.measure_ne_top
  apply hlt.not_ge
  calc
    _ ≤ volume.real F * probe s l := mul_le_mul_of_nonneg_right hl (probe_pos s l).le
    _ = ∫ _x in F, probe s l := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ x in F, probe s (g x) := by
      refine setIntegral_mono_on (integrableOn_const hf) (hi.mono_set hsub) hF ?_
      intro x hx
      exact probe_mono (by linarith : 0 < s) (by linarith only [hg x,hx.2])
    _ ≤ B := setIntegral_mono_set hi (Eventually.of_forall fun _ => (probe_pos _ _).le)
      (Eventually.of_forall fun _ hx => hsub hx)

theorem probe_estimate {F g : Field} (hF : IntegrableOn F cell)
    (hm : Measurable g) (hs : 0 < s) (h : ∀ x ∈ cell, x ≠ 0 → probe s (g x) ≤ F x) :
    IntegrableOn (fun x => probe s (g x)) cell ∧
      (∫ x in cell, probe s (g x)) ≤ ∫ x in cell, F x := by
  have he : ∀ᵐ x ∂volume.restrict cell, probe s (g x) ≤ F x := by
    filter_upwards [ae_restrict_mem (show MeasurableSet cell from measurableSet_Icc),
      ae_restrict_of_ae almost_nonzero] with x hx hx'
    exact h x hx hx'
  have hi : IntegrableOn (fun x => probe s (g x)) cell := by
    refine hF.mono' ((probe_continuous hs).measurable.comp hm).aestronglyMeasurable ?_
    exact he.mono fun x hx => by rw [Real.norm_of_nonneg (probe_pos _ _).le]; exact hx
  exact ⟨hi,setIntegral_mono_ae_restrict hi hF he⟩

end GsqgSingular.Causal.Observed.EndMap

namespace GsqgSingular.Causal.Observed.Diagonal

open EndMap Terminal

variable {α b P M s : ℝ} {A B : ℝ → ℝ} {f z : Field} {χ : Path} {v : Velocity}

theorem History.probe_uniform (h : History α b P f χ v z M A B) (hb : 0 < b) (hs : 0 < s)
    (hs' : s < 1/2) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 P,
      (IntegrableOn (fun x => probe s ‖fderiv ℝ (v t) x‖) cell ∧
        (∫ x in cell, probe s ‖fderiv ℝ (v t) x‖) ≤ K) ∧
      (IntegrableOn (fun x => probe s |rotation (v t) x|) cell ∧
        (∫ x in cell, probe s |rotation (v t) x|) ≤ K) := by
  obtain ⟨F,hF,h'⟩ := probe_domination hb h.2.2.2.2.2.2.1 h.1.blowup.2.1
    h.1.velocity.2.2.2.2.2.2.1 hs hs'
  refine ⟨∫ x in cell, F x,?_⟩
  intro t ht
  have hm : Measurable (rotation (v t)) :=
    Shear.continuous_curl.measurable.comp (measurable_fderiv ℝ _)
  constructor
  · exact probe_estimate hF (measurable_fderiv ℝ _).norm hs fun x hx hx' =>
      (probe_mono hs (le_mul_of_one_le_left (norm_nonneg _) one_le_two)).trans (h' t ht x hx hx')
  exact probe_estimate (g := fun x => |rotation (v t) x|) hF hm.norm hs fun x hx hx' =>
    (probe_mono hs (Shear.curl_le _)).trans (h' t ht x hx hx')

theorem History.integrability (h : History α b P f χ v z M A B) (hb : 0 < b) (hs : 0 < s) :
    (IntegrableOn (fun x => probe s ‖fderiv ℝ (v P) x‖) cell ↔ s < 1/2) ∧
    (IntegrableOn (fun x => probe s |rotation (v P) x|) cell ↔ s < 1/2) := by
  obtain ⟨C,_,hlo,_⟩ := h.tail_bounds hb
  have hp := right_mem_Icc.mpr h.1.blowup.2.1.le
  constructor
  · refine ⟨fun hi => lt_of_not_ge (fun hs' => probe_failure (g := fun x => ‖fderiv ℝ (v P) x‖) hs' ?_ hlo hi),fun hs' =>
      ((h.probe_uniform hb hs hs').choose_spec P hp).1.1⟩
    exact fun x => (le_abs_self _).trans (Shear.curl_le _)
  refine ⟨fun hi => lt_of_not_ge (fun hs' => probe_failure (g := fun x => |rotation (v P) x|) hs' ?_ hlo hi),fun hs' =>
    ((h.probe_uniform hb hs hs').choose_spec P hp).2.1⟩
  exact fun x => (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) one_le_two)

end GsqgSingular.Causal.Observed.Diagonal
