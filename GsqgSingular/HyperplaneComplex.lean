module

public import GsqgSingular.HyperplaneFrozen
public import Mathlib.Analysis.Complex.Norm

@[expose] public section

/-!
# The two quadratures of a general complex source

Write a positive Fourier mode as U + iV in the realified coordinates.
For a terminal normal in the invariant real space the original complex
bracket is `[y,V] - i [y,U]`. We use two real constraints and recover
the exact constant in `ev:bound` in the square-sum norm.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set GsqgSingular.Propagator

variable {E : Type*} [NormedAddCommGroup E]

theorem integrable_map_time {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℝ E] {a b : ℝ} {F : ℝ → E} (P : E →L[ℝ] V)
    (hF : IntervalIntegrable F volume a b) :
    IntervalIntegrable (fun r => P (F r)) volume a b :=
  ⟨P.integrable_comp hF.1,P.integrable_comp hF.2⟩

theorem pair_cauchy {V : Type*} [NormedAddCommGroup V] (x : Pair E) (y : Pair V) :
    ‖x.fst‖ * ‖y.fst‖ + ‖x.snd‖ * ‖y.snd‖ ≤ ‖x‖ * ‖y‖ := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  linarith only [sq_nonneg (‖x.fst‖ * ‖y.snd‖ - ‖x.snd‖ * ‖y.fst‖)]

theorem pair_cauchy_complex (x : Pair E) (z : ℂ) :
    ‖x.fst‖ * |-z.im| + ‖x.snd‖ * |z.re| ≤ ‖x‖ * ‖z‖ := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,WithLp.prod_norm_sq_eq_of_L2,Complex.sq_norm,Complex.normSq_apply]
  have h := sq_nonneg (‖x.fst‖ * |z.re| - ‖x.snd‖ * |-z.im|)
  rw [← sq z.re,← sq z.im, ← sq_abs z.re,← sq_abs z.im,abs_neg]
  rw [abs_neg] at h
  linarith only [h]

variable [InnerProductSpace ℝ E]

def copy₁ : Pair E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E E).comp (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toContinuousLinearMap

def copy₂ : Pair E →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ E E).comp (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toContinuousLinearMap

def complexTrace (J : Rotation E) (y : E) (x : Pair E) : ℂ :=
  ⟨bracket J y x.snd,-bracket J y x.fst⟩

theorem complexTrace_eq {J : Rotation E} {y : E} {x : Pair E} {z : ℂ} :
    complexTrace J y x = z ↔ bracket J y x.fst = -z.im ∧ bracket J y x.snd = z.re := by
  rw [Complex.ext_iff]
  change bracket J y x.snd = z.re ∧ -bracket J y x.fst = z.im ↔ _
  rw [neg_eq_iff_eq_neg,and_comm]

variable {a t b N K : ℝ} {F : ℝ → Pair E}

theorem pair_data (hat : a ≤ t) (x : Pair E) (y : E) (z : ℂ)
    (hF : IntervalIntegrable F volume a t) :
    ‖x.fst‖ * dataSize a t y (-z.im) (fun r => (F r).fst) +
    ‖x.snd‖ * dataSize a t y z.re (fun r => (F r).snd) ≤
    ‖x‖ * (‖z‖ / ‖y‖ + ∫ r in a..t, ‖F r‖) := by
  have h₁ : IntervalIntegrable (fun r => ‖x.fst‖ * ‖(F r).fst‖) volume a t :=
    (integrable_map_time copy₁ hF).norm.const_mul _
  have h₂ : IntervalIntegrable (fun r => ‖x.snd‖ * ‖(F r).snd‖) volume a t :=
    (integrable_map_time copy₂ hF).norm.const_mul _
  have h := intervalIntegral.integral_mono_on hat (h₁.add h₂)
    (hF.norm.const_mul ‖x‖) (fun r _ => pair_cauchy x (F r))
  rw [intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  have hz := div_le_div_of_nonneg_right (pair_cauchy_complex x z) (norm_nonneg y)
  rw [add_div,mul_div_assoc,mul_div_assoc ‖x.snd‖,mul_div_assoc ‖x‖] at hz
  unfold dataSize
  linarith only [h,hz]

theorem pair_bound (hat : a ≤ t) (x : Pair E) (y : E) (z : ℂ)
    (hF : IntervalIntegrable F volume a t) (hK : 0 ≤ K)
    (h₁ : ‖x.fst‖ ≤ K * dataSize a t y (-z.im) (fun r => (F r).fst))
    (h₂ : ‖x.snd‖ ≤ K * dataSize a t y z.re (fun r => (F r).snd)) :
    ‖x‖ ≤ K * (‖z‖ / ‖y‖ + ∫ r in a..t, ‖F r‖) := by
  rcases eq_or_ne x 0 with hzero | hne
  · rw [hzero,norm_zero]
    exact mul_nonneg hK (add_nonneg (by positivity)
      (intervalIntegral.integral_nonneg_of_forall hat (fun _ => norm_nonneg _)))
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hne)
  rw [← sq,WithLp.prod_norm_sq_eq_of_L2]
  linarith only [mul_le_mul_of_nonneg_left h₁ (norm_nonneg x.fst),
    mul_le_mul_of_nonneg_left h₂ (norm_nonneg x.snd),
    mul_le_mul_of_nonneg_left (pair_data hat x y z hF) hK]

namespace Evolution

variable {S : Evolution E a t b} {X : ℝ → Pair E} {x : Pair E} {y : E} {z : ℂ}

def doubled (S : Evolution E a t b) (r : ℝ) := block (S.A r) (S.A r)

theorem contDouble (S : Evolution E a t b) : ContinuousOn S.doubled (Icc a t) :=
  block_continuousOn S.contA S.contA

theorem components (h : Propagator.Solves S.doubled F a t a x X) :
    Propagator.Solves S.A (fun r => (F r).fst) a t a x.fst (fun r => (X r).fst) ∧
    Propagator.Solves S.A (fun r => (F r).snd) a t a x.snd (fun r => (X r).snd) :=
  ⟨intertwine (B := S.A) copy₁ (fun _ _ _ => rfl) h,
    intertwine (B := S.A) copy₂ (fun _ _ _ => rfl) h⟩

variable [CompleteSpace E]

def initialDouble (S : Evolution E a t b) (y : E) (z : ℂ) (F : ℝ → Pair E) : Pair E :=
  WithLp.toLp 2 (S.initial y (-z.im) (fun r => (F r).fst),
    S.initial y z.re (fun r => (F r).snd))

def selectedDouble (S : Evolution E a t b) (y : E) (z : ℂ)
    (hF : IntervalIntegrable F volume a t) : ℝ → Pair E :=
  solveInt S.contDouble hF a (S.initialDouble y z F)

theorem selectedDouble_solves (S : Evolution E a t b) (hat : a ≤ t) (y : E) (z : ℂ)
    (hF : IntervalIntegrable F volume a t) :
    Propagator.Solves S.doubled F a t a (S.initialDouble y z F) (S.selectedDouble y z hF) :=
  solveInt_solves S.contDouble hF (left_mem_Icc.mpr hat) _

theorem selectedDouble_parts (S : Evolution E a t b) (y : E) (z : ℂ)
    (hF : IntervalIntegrable F volume a t) {r : ℝ} (hr : r ∈ Icc a t) :
    (S.selectedDouble y z hF r).fst = S.selected y (-z.im) (integrable_map_time copy₁ hF) r ∧
    (S.selectedDouble y z hF r).snd = S.selected y z.re (integrable_map_time copy₂ hF) r := by
  have hat := hr.1.trans hr.2
  have ha := left_mem_Icc.mpr hat
  obtain ⟨h₁,h₂⟩ := components (S.selectedDouble_solves hat y z hF)
  exact ⟨solves_unique S.contA (integrable_map_time copy₁ hF) ha h₁
    (solveInt_solves S.contA _ ha _) hr,solves_unique S.contA (integrable_map_time copy₂ hF) ha h₂
    (solveInt_solves S.contA _ ha _) hr⟩

theorem selectedDouble_terminal (S : Evolution E a t b) (hat : a ≤ t) (hy : y ≠ 0)
    (z : ℂ) (hF : IntervalIntegrable F volume a t) :
    complexTrace S.J y (S.selectedDouble y z hF t) = z := by
  obtain ⟨h₁,h₂⟩ := S.selectedDouble_parts y z hF (right_mem_Icc.mpr hat)
  rw [complexTrace_eq,h₁,h₂,S.selected_terminal hat hy,S.selected_terminal hat hy]
  exact ⟨rfl,rfl⟩

theorem initialDouble_min (hat : a ≤ t) (hy : y ≠ 0)
    (h : Propagator.Solves S.doubled F a t a x X) (hc : complexTrace S.J y (X t) = z) :
    ‖S.initialDouble y z F‖ ≤ ‖x‖ := by
  obtain ⟨h₁,h₂⟩ := components h
  obtain ⟨hc₁,hc₂⟩ := complexTrace_eq.mp hc
  have h₁' := initial_minimum (S := S) hat hy (X := fun r => (X r).fst)
    (F := fun r => (F r).fst) ⟨h₁.1,h₁.2.2⟩ hc₁
  have h₂' := initial_minimum (S := S) hat hy (X := fun r => (X r).snd)
    (F := fun r => (F r).snd) ⟨h₂.1,h₂.2.2⟩ hc₂
  rw [h.2.1] at h₁' h₂'
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁' 2)
    (pow_le_pow_left₀ (norm_nonneg _) h₂' 2)

theorem selectedDouble_bound (hB : S.Bounds N) (hy : y ≠ 0)
    (ht : S.NonnegOnPlane t y) (z : ℂ) (hF : IntervalIntegrable F volume a t)
    {r : ℝ} (hr : r ∈ Icc a t) :
    ‖S.selectedDouble y z hF r‖ ≤ 6 * factor b N * Real.sqrt (factor b N) *
      (‖z‖ / ‖y‖ + ∫ u in a..t, ‖F u‖) := by
  obtain ⟨h₁,h₂⟩ := S.selectedDouble_parts y z hF hr
  refine pair_bound (hr.1.trans hr.2) _ _ _ hF
    (mul_nonneg (mul_nonneg (by norm_num) hB.factor_nonneg) (Real.sqrt_nonneg _)) ?_ ?_
  · rw [h₁]
    exact selected_bound hB hy ht _ _ hr
  · rw [h₂]
    exact selected_bound hB hy ht _ _ hr

end Evolution
end GsqgSingular.Hyperplane
