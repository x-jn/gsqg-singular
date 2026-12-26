/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.PVCommutator

@[expose] public section

/-!
# Differentiation of finite-range principal values on the plane

The operator accepts nonperiodic functions, with no bounds at infinity.
Only the compact neighborhood of the observation point is used. A
single compensated difference remains after each derivative.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff Topology

namespace GsqgSingular.EarlyKernel
open PV PV.Convolution
open GlobalEnergy (Word jet step axis)

variable {d C A : ℝ} {k : Field} {x : Point} {n : ℕ}

/-- R is fixed to one in the singular envelope. The support radius d
uses the product norm, so the support can fill the closed square. -/
structure LocalKernel (k : Field) (d C : ℝ) : Prop where
  pos : 0 < d
  bound : Bound k 1 C
  support : ∀ z, k z ≠ 0 → ‖z‖ ≤ d

namespace LocalKernel

section Banach
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E}

def part (k : Field) (f : Point → E) (x z : Point) : E := k z • (f (x-z) - f x)

def applyPV (k : Field) (f : Point → E) (x : Point) : E := ∫ z, part k f x z

theorem part_measurable (hk : LocalKernel k d C) (hf : Continuous f) (x : Point) :
    AEStronglyMeasurable (part k f x) volume :=
  hk.bound.measurable.aestronglyMeasurable.smul
    ((hf.comp (continuous_const.sub continuous_id)).sub continuous_const).aestronglyMeasurable

theorem shift_mem {x z : Point} (hz : ‖z‖ ≤ d) :
    x-z ∈ Metric.closedBall x d := by
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, sub_sub_cancel]
  exact hz

theorem difference (hf : ContDiff ℝ 1 f) (hA : 0 ≤ A)
    (hD : ∀ y ∈ Metric.closedBall x d, ‖fderiv ℝ f y‖ ≤ A)
    {z : Point} (hz : ‖z‖ ≤ d) :
    ‖f (x-z) - f x‖ ≤ A * radius z := by
  have ht := (convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hf.differentiable one_ne_zero y) hD (shift_mem hz)
    (Metric.mem_closedBall_self ((norm_nonneg _).trans hz))
  rw [sub_sub_cancel, norm_sub_rev] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (norm_le_radius _) hA)

theorem part_bound (hk : LocalKernel k d C) (hf : ContDiff ℝ 1 f) (hA : 0 ≤ A)
    (h₀ : ∀ y ∈ Metric.closedBall x d, ‖f y‖ ≤ A)
    (hD : ∀ y ∈ Metric.closedBall x d, ‖fderiv ℝ f y‖ ≤ 2*A) (z : Point) :
    ‖part k f x z‖ ≤ envelope 1 k z * (2*A) := by
  by_cases hz : k z = 0
  · simp [part, envelope, hz]
  have hs := hk.support z hz
  rw [part, norm_smul, Real.norm_eq_abs, envelope, mul_assoc, modulus, div_one]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rcases le_total (radius z) 1 with h|h
  · rw [min_eq_left h, mul_comm]
    exact difference hf (by positivity) hD hs
  · rw [min_eq_right h, one_mul, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h₀ _ (shift_mem hs))
      (h₀ _ (Metric.mem_closedBall_self hk.pos.le)))

/-- Local domination suffices for differentiation. The extra unit is
used only to justify the limit, never in the final pointwise bound. -/
theorem majorant (hk : LocalKernel k d C) (hf : ContDiff ℝ 1 f) (x : Point) :
    ∃ M : Field, Integrable M ∧ ∀ y ∈ Metric.ball x 1, ∀ z, ‖part k f y z‖ ≤ M z := by
  have hc := isCompact_closedBall x (1+d)
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨fun z => envelope 1 k z * (2 * (|A|+|B|)),
    hk.bound.integrable.mul_const _, fun y hy => ?_⟩
  have hs : Metric.closedBall y d ⊆ Metric.closedBall x (1+d) := by
    intro w hw
    rw [Metric.mem_closedBall] at hw ⊢
    linarith [dist_triangle w y x, Metric.mem_ball.mp hy]
  exact hk.part_bound hf (by positivity)
    (fun w hw => (hA w (hs hw)).trans ((le_abs_self _).trans
      (le_add_of_nonneg_right (abs_nonneg _))))
    (fun w hw => (hB w (hs hw)).trans (by linarith [le_abs_self B, abs_nonneg A, abs_nonneg B]))

theorem integrable (hk : LocalKernel k d C) (hf : ContDiff ℝ 1 f) (x : Point) :
    Integrable (part k f x) := by
  obtain ⟨M,hM,hm⟩ := hk.majorant hf x
  exact hM.mono' (hk.part_measurable hf.continuous x)
    (Eventually.of_forall (hm x (Metric.mem_ball_self zero_lt_one)))

theorem pointwise [CompleteSpace E] (hk : LocalKernel k d C) (hf : ContDiff ℝ 1 f) (hA : 0 ≤ A)
    (h₀ : ∀ y ∈ Metric.closedBall x d, ‖f y‖ ≤ A)
    (hD : ∀ y ∈ Metric.closedBall x d, ‖fderiv ℝ f y‖ ≤ 2*A) :
    ‖applyPV k f x‖ ≤ C * (2*A) := by
  have hi := hk.bound.integrable.mul_const (2*A)
  refine (norm_integral_le_of_norm_le hi
    (Eventually.of_forall (hk.part_bound hf hA h₀ hD))).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hk.bound.mass (by positivity)

theorem continuous [CompleteSpace E] (hk : LocalKernel k d C) (hf : ContDiff ℝ 1 f) :
    Continuous (applyPV k f) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨M,hM,hm⟩ := hk.majorant hf x
  refine continuousAt_of_dominated (F := part k f)
    (Eventually.of_forall (hk.part_measurable hf.continuous)) ?_ hM ?_
  · filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    exact Eventually.of_forall (hm y hy)
  · filter_upwards with z
    exact (continuous_const.smul
      ((hf.continuous.comp (continuous_id.sub continuous_const)).sub hf.continuous)).continuousAt

theorem derivative [CompleteSpace E] (hk : LocalKernel k d C) (hf : ContDiff ℝ 2 f) (x : Point) :
    HasFDerivAt (applyPV k f) (applyPV k (fderiv ℝ f) x) x := by
  have hf' : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  obtain ⟨M,hM,hm⟩ := hk.majorant hd x
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := part k f) (F' := part k (fderiv ℝ f))
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall (hk.part_measurable hf.continuous)) (hk.integrable hf' x)
    (hk.part_measurable hd.continuous x)
    (Eventually.of_forall fun z y hy => hm y hy z) hM ?_
  filter_upwards with z y _
  have h : HasFDerivAt (fun w => f (w-z)) (fderiv ℝ f (y-z)) y := by
    simpa using! (hf'.differentiable one_ne_zero (y-z)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub (hasFDerivAt_const z y))
  exact (h.sub (hf'.differentiable one_ne_zero y).hasFDerivAt).const_smul (k z)

theorem regular [CompleteSpace E] (hk : LocalKernel k d C) (hf : ContDiff ℝ (n+1 : ℕ) f) :
    ContDiff ℝ n (applyPV k f) := by
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact hk.continuous (by simpa using hf)
  | succ n ih =>
    have h : ContDiff ℝ 2 f := hf.of_le (by
      exact_mod_cast (show 2 ≤ n+1+1 by omega))
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hk.derivative h x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (applyPV k f) = applyPV k (fderiv ℝ f) from
      funext fun x => (hk.derivative h x).fderiv]
    exact ih (hf.fderiv_right (by simp))

end Banach

variable {f g : Field}

theorem action_add (hk : LocalKernel k d C) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    action k (f+g) = action k f + action k g := by
  funext x
  have h (z : Point) : k z * ((f+g) (x-z) - (f+g) x) =
      part k f x z + part k g x z := by
    simp only [Pi.add_apply, part, smul_eq_mul]
    ring
  rw [action]
  simp_rw [h]
  exact integral_add (hk.integrable hf x) (hk.integrable hg x)

theorem action_step (hk : LocalKernel k d C) (hf : ContDiff ℝ 2 f) (i : Bool) :
    step 1 i (action k f) = action k (step 1 i f) := by
  funext x
  change fderiv ℝ (applyPV k f) x _ = _
  rw [(hk.derivative hf x).fderiv, applyPV, ContinuousLinearMap.integral_apply
    (hk.integrable (hf.fderiv_right (m := 1) (by norm_num)) x)]
  rfl

theorem step_norm {y : Point} (hA : 0 ≤ A) (h : ∀ i, |step 1 i f y| ≤ A) :
    ‖fderiv ℝ f y‖ ≤ 2*A := by
  have hi (i : Bool) : |fderiv ℝ f y (axis i)| ≤ A := by
    simpa only [GlobalEnergy.step_apply, one_mul] using h i
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [EnergyUnique.gradient_components]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Real.norm_eq_abs (fderiv ℝ f y (1,0)),
    Real.norm_eq_abs (fderiv ℝ f y (0,1))]
  exact (add_le_add (mul_le_mul (norm_fst_le z) (hi false) (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le z) (hi true) (abs_nonneg _) (norm_nonneg _))).trans_eq (by ring)

theorem action_bound (hk : LocalKernel k d C) (hf : ContDiff ℝ 1 f) (hA : 0 ≤ A)
    (h₀ : ∀ y, ‖x-y‖ ≤ d → |f y| ≤ A)
    (hD : ∀ i y, ‖x-y‖ ≤ d → |step 1 i f y| ≤ A) :
    |action k f x| ≤ C * (2*A) := by
  have hs (y : Point) (hy : y ∈ Metric.closedBall x d) : ‖x-y‖ ≤ d := by
    rwa [← dist_eq_norm, dist_comm, ← Metric.mem_closedBall]
  rw [← Real.norm_eq_abs]
  exact hk.pointwise hf hA (fun y hy => (Real.norm_eq_abs _).trans_le (h₀ y (hs y hy)))
    (fun y hy => step_norm hA fun i => hD i y (hs y hy))

theorem action_jet (hk : LocalKernel k d C) (hf : ContDiff ℝ n f)
    {w : Word} (hw : w.length < n) :
    jet 1 w (action k f) = action k (jet 1 w f) := by
  induction w using List.reverseRecOn generalizing n f with
  | nil => rfl
  | append_singleton w i ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_append, List.length_singleton] at hw
      have hc : ContDiff ℝ 2 f := hf.of_le (by exact_mod_cast (show 2 ≤ n+1 by omega))
      have hs : ContDiff ℝ n (step 1 i f) :=
        (hf.fderiv_right (m := n) (by simp)).clm_apply contDiff_const
      rw [GlobalEnergy.jet_snoc, GlobalEnergy.jet_snoc, hk.action_step hc, ih hs (by omega)]

/-- Only derivatives on the radius ε square enter the difference.
The common mass bound is used at ε, independently of the radius d. -/
theorem error {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Point → E} {l : Field} {D M ε : ℝ}
    (hk : LocalKernel k d C) (hl : LocalKernel l d D)
    (hε : 0 < ε) (hk' : Bound k ε M) (hl' : Bound l ε M)
    (he : ∀ z, ε < radius z → k z = l z)
    (hf : ContDiff ℝ 1 f) (hA : 0 ≤ A)
    (hD' : ∀ y ∈ Metric.closedBall x ε, ‖fderiv ℝ f y‖ ≤ 2*A) :
    ‖applyPV k f x - applyPV l f x‖ ≤ (M + M) * (ε * (2*A)) := by
  have hdif (z : Point) (hz : radius z ≤ ε) (m : Field) :
      ‖part m f x z‖ ≤ envelope ε m z * (ε * (2*A)) := by
    rw [part, norm_smul, Real.norm_eq_abs, envelope, modulus,
      min_eq_left (div_le_one_of_le₀ hz hε.le), mul_assoc, ← mul_assoc (radius z / ε),
      div_mul_cancel₀ _ hε.ne', mul_comm (radius z)]
    exact mul_le_mul_of_nonneg_left
      (difference hf (by positivity) hD' ((norm_le_radius z).trans hz)) (abs_nonneg _)
  rw [applyPV, applyPV, ← integral_sub (hk.integrable hf x) (hl.integrable hf x)]
  have hi := (hk'.integrable.add hl'.integrable).mul_const (ε * (2*A))
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun z => ?_)).trans ?_
  · change ‖part k f x z - part l f x z‖ ≤
      (envelope ε k z + envelope ε l z) * (ε * (2*A))
    rcases le_or_gt (radius z) ε with hz|hz
    · rw [add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hdif z hz k) (hdif z hz l))
    · rw [part, part, he z hz, sub_self, norm_zero]
      exact mul_nonneg (add_nonneg (envelope_nonneg hε k z) (envelope_nonneg hε l z))
        (by positivity)
  rw [integral_mul_const]
  simp only [Pi.add_apply]
  rw [integral_add hk'.integrable hl'.integrable]
  exact mul_le_mul_of_nonneg_right (add_le_add hk'.mass hl'.mass) (by positivity)

theorem action_error {l : Field} {D M ε : ℝ}
    (hk : LocalKernel k d C) (hl : LocalKernel l d D)
    (hε : 0 < ε) (hk' : Bound k ε M) (hl' : Bound l ε M)
    (he : ∀ z, ε < radius z → k z = l z)
    (hf : ContDiff ℝ 1 f) (hA : 0 ≤ A)
    (hD : ∀ i y, ‖x-y‖ ≤ ε → |step 1 i f y| ≤ A) :
    |action k f x - action l f x| ≤ (M + M) * (ε * (2*A)) := by
  have hD' (y : Point) (hy : y ∈ Metric.closedBall x ε) :
      ‖fderiv ℝ f y‖ ≤ 2*A := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hy
    exact step_norm hA (fun i => hD i y hy)
  rw [← Real.norm_eq_abs]
  exact hk.error hl hε hk' hl' he hf hA hD'

end LocalKernel
end GsqgSingular.EarlyKernel
