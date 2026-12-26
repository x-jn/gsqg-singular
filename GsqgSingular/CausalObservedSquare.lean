/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedL2
public import GsqgSingular.CausalFrame

@[expose] public section

/-!
# Recovering a localized gradient from a comparison profile

A bounded measurable profile with an actual constant region suffices
for the derivative of the cutoff velocity at zero. The identity uses
two smooth exterior potentials, so it needs no extension of the
comparison profile to a periodic function.
-/

noncomputable section
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.Causal.Observed
open PV PV.Convolution

variable {α r d δ U ε : ℝ} {O : Point →L[ℝ] Point} {f : Field}

private theorem shift_bound (hb : ∀ y, f y ∈ Icc 0 1) (y : Point) : |f y - 1| ≤ 1 :=
  abs_le.mpr ⟨by linarith [(hb y).1], by linarith [(hb y).2]⟩

theorem square_near (ha : 1 < α) (hu : α < 2) (hr : 0 < r) (hd : 0 < d)
    (hO : ∀ y, radius (O y) = radius y) (hf : Measurable f)
    (hb : ∀ y, f y ∈ Icc 0 1) (hz : ∀ y, radius y ≤ r → f y = 1) :
    squareVelocity α d O f =ᶠ[𝓝 (0:Point)] exteriorVelocity α (r/8) O (fun y => f y - 1) -
      exteriorVelocity α d O (fun y => f y - 1) := by
  have hr' : 0 < r/8 := by positivity
  filter_upwards [ball_mem_nhds (0:Point) hr'] with y hy
  rw [mem_ball,dist_zero_right] at hy
  have hy' := hz y (by linarith only [hy,hr,radius_le_twice y])
  let g := fun y => f y - 1
  have hi (R : ℝ) (hR : 0 < R) (i : Bool) :
      Integrable (fun z => correction α 1 R O i z * g (y-z)) :=
    (correction_integrable ha hu zero_lt_one hR hO i).1.mul_bdd (c := 1)
      ((hf.sub measurable_const).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun _ => (Real.norm_eq_abs _).le.trans (shift_bound hb _))
  have he (i : Bool) : action (scaled α 1 (mask d O) i) f y =
      (∫ z, correction α 1 (r/8) O i z * g (y-z)) -
        ∫ z, correction α 1 d O i z * g (y-z) := by
    rw [← integral_sub (hi _ hr' i) (hi _ hd i), action]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    dsimp only [g]
    rw [hy']
    by_cases h : radius z ≤ 2 * (r/8)
    · have h1 : f (y-z) = 1 := hz _ ((radius_le_twice _).trans
        (by linarith only [hr,hy,norm_sub_le y z,norm_le_radius z,h]))
      rw [h1,sub_self,mul_zero,mul_zero,mul_zero,sub_zero]
    · rw [(correction_eq_physical α hr' hO i (lt_of_not_ge h)).eq_of_nhds,
        correction, Pi.sub_apply, physicalKernel]
      ring
  exact Prod.ext (he false) (he true)

theorem square_at_zero (ha : 1 < α) (hu : α < 2) (hr : 0 < r) (hd : 0 < d)
    (hO : ∀ y, radius (O y) = radius y) (hf : Measurable f)
    (hb : ∀ y, f y ∈ Icc 0 1) (hz : ∀ y, radius y ≤ r → f y = 1) :
    DifferentiableAt ℝ (squareVelocity α d O f) 0 := by
  have hh (R : ℝ) (hR : 0 < R) :
      DifferentiableAt ℝ (exteriorVelocity α R O (fun y => f y - 1)) 0 :=
    (exterior_smooth ha hR hO (hf.sub measurable_const) (shift_bound hb)).differentiable (by simp) _
  exact ((hh _ (by positivity : 0 < r/8)).sub (hh d hd)).congr_of_eventuallyEq
    (square_near ha hu hr hd hO hf hb hz)

theorem square_entry (ha : 1 < α) (hu : α < 2) (hr : 0 < r) (hd : 0 < d)
    (hO : ∀ y, radius (O y) = radius y) (hf : Measurable f)
    (hb : ∀ y, f y ∈ Icc 0 1) (hz : ∀ y, radius y ≤ r → f y = 1)
    (i : Bool) (v : Point) :
    component i (fderiv ℝ (squareVelocity α d O f) 0 v) =
      (∫ y, (f y - 1) * entryKernel α i v y) -
      fderiv ℝ (fun z => component i (exteriorVelocity α d O (fun y => f y - 1) z)) 0 v := by
  let E := fun R => exteriorVelocity α R O (fun y => f y - 1)
  have hh (R : ℝ) (hR : 0 < R) : DifferentiableAt ℝ (E R) 0 :=
    (exterior_smooth ha hR hO (hf.sub measurable_const) (shift_bound hb)).differentiable (by simp) _
  have hr' : 0 < r/8 := by positivity
  have hread {V : Point → Point} (h : DifferentiableAt ℝ V 0) :
      component i (fderiv ℝ V 0 v) = fderiv ℝ (fun z => component i (V z)) 0 v := by
    cases i
    · exact congrArg (fun D : Point →L[ℝ] ℝ => D v) h.hasFDerivAt.fst.fderiv.symm
    · exact congrArg (fun D : Point →L[ℝ] ℝ => D v) h.hasFDerivAt.snd.fderiv.symm
  rw [(square_near ha hu hr hd hO hf hb hz).fderiv_eq, fderiv_sub (hh _ hr') (hh _ hd),
    (show ∀ D E : Point →L[ℝ] Point, (D-E) v = D v - E v by intros; rfl)]
  have hcomp (x y : Point) : component i (x-y) = component i x - component i y := by
    cases i <;> rfl
  rw [hcomp, hread (hh _ hd), hread (hh _ hr')]
  refine congrArg (· - fderiv ℝ (fun z => component i (E d z)) 0 v) ?_
  unfold E
  rw [exterior_fderiv (f := fun y => f y - 1) ha hr' hO (hf.sub measurable_const) (shift_bound hb)]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [zero_sub]
  by_cases hy : radius y ≤ r
  · rw [hz y hy,sub_self,zero_mul,zero_mul]
  · rw [(correction_eq_physical α hr' hO i (z := -y) (by rw [radius_neg]; linarith)).fderiv_eq]
    rfl

/-- The estimate compares the actual uncut periodic multiplier with a
possibly nonperiodic comparison profile and the physical square cutoff. -/
theorem profile_gain (ha : 1 < α) (hu : α < 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {δ d U ε : ℝ} {O : Point →L[ℝ] Point} {q f : Field},
      0 < δ → 0 < U → U ≤ d → 0 ≤ ε → (∀ y, radius (O y) = radius y) →
      SmoothPeriodic q → Continuous f →
      (∀ y, q y ∈ Icc 0 1) → (∀ y, f y ∈ Icc 0 1) →
      (∀ y, radius y ≤ δ/2 → q y = 1) → (∀ y, radius y ≤ δ/2 → f y = 1) →
      (∫ y in core (U*δ), (q y - f y) ^ 2) ≤ (δ*ε)^2 →
      ‖fderiv ℝ (Synthesis.velocity α q) 0 - fderiv ℝ (squareVelocity α (δ*d) O f) 0‖ ≤
        K * (ε + U ^ (-α)) * δ ^ (-α) := by
  obtain ⟨C,hC,hL⟩ := gradient_l2 ha
  obtain ⟨B,hB,hE⟩ := exterior_derivative_bound ha 1
  have hα := zero_lt_one.trans ha
  let F := B * (2 * Real.pi / α) * (1/4:ℝ)^(-α)
  have hF : 0 < F := by unfold F; positivity
  refine ⟨C+F,by positivity,?_⟩
  intro δ d U ε O q f hδ hU hd hε hO hq hf hqb hfb hqz hfz he
  have hd' := hU.trans_le hd
  have hr : 0 < δ/2 := by positivity
  have hR := mul_pos hδ hd'
  have hdec := Real.rpow_le_rpow_of_nonpos hU hd (neg_nonpos.mpr hα.le)
  have hfar : B * farMass (α+1) (δ*d/4) ≤ F * (ε + U^(-α)) * δ^(-α) := by
    rw [show δ*d/4 = (1/4)*(d*δ) by ring, mass_mul (by norm_num) (mul_pos hd' hδ),
      Real.mul_rpow hd'.le hδ.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hdec.trans (le_add_of_nonneg_left hε)) hF.le) (Real.rpow_nonneg hδ.le (-α)))
    unfold F
    exact le_of_eq (by ring)
  have hdiff (y : Point) : |q y - f y| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hqb y).1,(hfb y).2],by linarith [(hqb y).2,(hfb y).1]⟩
  have hmain := hL (f := fun y => q y - f y) hδ hε hU (hq.1.continuous.sub hf)
    (fun y hy => by rw [hqz y hy,hfz y hy,sub_self]) hdiff he
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hentry (i : Bool) :
      |component i (fderiv ℝ (Synthesis.velocity α q) 0 v) -
        component i (fderiv ℝ (squareVelocity α (δ*d) O f) 0 v)| ≤
        (C+F) * (ε + U^(-α)) * δ^(-α) * ‖v‖ := by
    have hiq := weighted_integrable (f := fun y => q y - 1) ha hr
      (hq.1.continuous.measurable.sub measurable_const) (fun y hy => sub_eq_zero.mpr (hqz y hy))
      (shift_bound hqb) i v
    have hif := weighted_integrable (f := fun y => f y - 1) ha hr
      (hf.measurable.sub measurable_const) (fun y hy => sub_eq_zero.mpr (hfz y hy))
      (shift_bound hfb) i v
    have hcorr := hE _ hR O hO (fun y => f y - 1) (hf.measurable.sub measurable_const)
      1 (shift_bound hfb) i 0
    rw [Nat.cast_one, one_mul, norm_iteratedFDeriv_one] at hcorr
    rw [gradient_flat ha hu hr hq hqz hqb, square_entry ha hu hr hR hO hf.measurable hfb hfz,
      (show ∀ x y z : ℝ, x - (y - z) = x - y + z by intros; ring), ← integral_sub hiq hif]
    have hide (y : Point) :
        (q y - 1) * entryKernel α i v y - (f y - 1) * entryKernel α i v y =
          (q y - f y) * entryKernel α i v y := by ring
    simp_rw [hide]
    refine (abs_add_le _ _).trans ((add_le_add (hmain i v)
      (show _ ≤ F * (ε + U^(-α)) * δ^(-α) * ‖v‖ from ?_)).trans_eq ?_)
    · rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hcorr.trans hfar) (norm_nonneg v))
    · ring
  rw [(show ∀ D E : Point →L[ℝ] Point, (D-E) v = D v - E v by intros; rfl), Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (hentry false) (hentry true)

end GsqgSingular.Causal.Observed
