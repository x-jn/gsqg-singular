/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphUniform

@[expose] public section

/-!
# Fixed powers of Q for the linear selection

The energy denominator at the join does not enter these constants.
The only use of an inverse amplitude is the terminal amplitude L⁻⁷⁸.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 680000
open Set Filter Real
namespace GsqgSingular.LateGraph.Range
open Horizontal VerticalJet StripTimes Propagator Hyperplane PacketBudget

variable (I : Range) {E : ℝ} (α : ℝ) (b c m : ℕ)

theorem bound_inv_step :
    I.Bounded (E := E) (fun _ A => (A.clock α b c).η⁻¹) := by
  have he : (fun (_l : ℝ) (A : Motion (nextScale _l) E) => (A.clock α b c).η⁻¹) =
      (fun l _ => (nextScale l ^ 40) ^ singularOrder α) := by
    funext l A
    change (jetRatio α (nextScale l))⁻¹ = _
    rw [jetRatio,one_div,inv_pow,inv_inv]
  rw [he]
  exact (I.bound_L.pow 40).pow _

theorem bound_jet :
    I.Bounded (E := E) (fun _ A => (A.clock α b c).jetCost m) :=
  ((I.bound_q.pow c).pow (m+1)).add ((I.bound_inv_step α b c).pow (m+1))

theorem bound_source :
    I.Bounded (E := E) (fun _ A => (A.clock α b c).yCost m) := by
  have hi : I.Bounded (E := E) (fun _ A => (A.clock α b c).r₀⁻¹) := by
    change I.Bounded (E := E) (fun l _ => (1/nextScale l ^ 78)⁻¹)
    simp only [one_div,inv_inv]
    exact I.bound_L.pow _
  exact (hi.mul (I.bound_const (by positivity : 0 ≤ √2+((m:ℝ)+1)))).add
    (I.bound_q.pow (WeightedStep.earlyExp E b))

theorem bound_work :
    I.Bounded (E := E) (fun _ A => (A.clock α b c).workCost m) := by
  have hr : I.Bounded (E := E) (fun _ A => (A.clock α b c).r₀) := by
    apply (I.bound_const (E := E) zero_le_one).mono
    intro l A _
    exact ⟨(A.clock α b c).rpos.le,
      (div_le_one (pow_pos A.positive 78)).mpr (one_le_pow₀ A.large)⟩
  exact (I.bound_q.pow b).add ((hr.mul (I.bound_jet α b c m)).mul (I.bound_L.pow 37))

theorem bound_scale :
    I.Bounded (E := E) (fun _ A => (A.stretch α b c).maxScale) := by
  have he : I.Bounded (E := E) (fun _ A => A.f⁻¹) := by
    apply (I.bound_const (E := E) (inv_nonneg.mpr I.pos.le)).mono
    exact fun _ A h => ⟨inv_nonneg.mpr A.freq.le,inv_anti₀ I.pos h.1⟩
  exact (I.bound_q.pow ⌈E⌉₊).add he

theorem bound_one {t : ℝ} (ht : 0 ≤ t) :
    I.Bounded (E := E) (fun _ A => (A.stretch α b c).oneCost m t) := by
  have h := (I.bound_scale (E := E) α b c).pow m
  exact (h.mul (I.bound_const (by positivity : 0 ≤ t * 2^m * 8))).mul h

theorem bound_shift {t : ℝ} (ht : 0 ≤ t) :
    I.Bounded (E := E) (fun _ A => (A.stretch α b c).shiftCost m t 1) := by
  have h := I.bound_scale (E := E) α b c
  exact (I.bound_one α b c m ht).mul (((I.bound_const zero_le_one).mul h).mul (h.pow (m+1)))

theorem bound_initial {r : Price E} (hr : I.Bounded r) :
    I.Bounded (fun l A => (A.clock α b c).initialCost (r l A) m) := by
  have he : I.Bounded (E := E) (fun _ A => exp ((A.clock α b c).base * (7/2))) := by
    apply (I.bound_const (E := E) (exp_pos (I.hi/16 * (7/2))).le).mono
    intro l A h
    exact ⟨(exp_pos _).le,exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h.2 (by norm_num : (0:ℝ) ≤ 16)) (by norm_num))⟩
  exact (he.mul (I.bound_const (by positivity : 0 ≤ (9/2:ℝ)^m))).mul hr

theorem bound_trace {t : Price E} (ht : I.Bounded t) {C : ℝ} (hC : 0 ≤ C) :
    I.Bounded (fun l A => (A.clock α b c).tracePrice (t l A) 1 C) := by
  have he := I.bound_q (E := E)
  have h := I.bound_const (E := E) zero_le_one
  exact ((ht.mul (he.pow b)).mul h).add
    (((he.mul ((he.pow b).add h)).mul (I.bound_L.pow 5)).mul (I.bound_const hC))

theorem bound_primitive {t r v : Price E} (ht : I.Bounded t) (hr : I.Bounded r)
    (hv : I.Bounded v) {C : ℝ} (hC : 0 ≤ C) :
    I.Bounded (fun l A => (A.clock α b c).primitiveCost m C (r l A) (t l A) (v l A)) :=
  ((I.bound_initial α b c m hr).mul (I.bound_trace α b c ht hC)).add ((I.bound_q.pow 2).mul hv)

theorem bound_comm {a v : Price E} (ha : I.Bounded a) (hv : I.Bounded v)
    {ε C M B₀ B₁ : ℝ} (D : KernelData ε m)
    (hC : 0 ≤ C) (hM : 0 < M) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) :
    I.Bounded (fun l A => (A.stretch α b c).commCost D B₀ B₁
      (a l A) C (v l A) (rounds (mass M l))) := by
  have h₁ := (I.bound_shift (E := E) α b c m D.cost_nonneg).mul (I.bound_const hB₁)
  have h₂ := ((I.bound_const (E := E) hB₀).mul (I.bound_log hM)).mul
    (I.bound_one α b c m (D.cutoffCost_nonneg (by norm_num : (0:ℝ) < 1/2)))
  have h₃ := (I.bound_jet (E := E) α b c m).mul (I.bound_const hC)
  exact (I.bound_source α b c m).mul
    (((h₁.add h₂).mul h₃).add ((ha.mul (I.bound_const hB₀)).mul hv))

end GsqgSingular.LateGraph.Range
