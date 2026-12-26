/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyApprox
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section

/-!
# Compactly supported spatial mollification

The kernel is chosen with integral one and support radius tending
to zero. The restricted derivative bound on the exterior velocity
survives on the support of the mollification up to arbitrary slack.
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Real ContDiff Topology Convolution Pointwise
namespace GsqgSingular.GlobalEnergy.Mollifier

variable {f g : Field} {m n : ℕ} {δ H : ℝ}

def radius (l : ℕ) : ℝ := 1 / ((l:ℝ)+1)

theorem tendsto_radius : Tendsto radius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def UnitMass (l : ℕ) (ρ : Field) : Prop :=
  ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ z, 0 ≤ ρ z) ∧
    (∫ z, ρ z) = 1 ∧ Function.support ρ ⊆ ball 0 (radius l)

theorem exists_unit (l : ℕ) : ∃ ρ, UnitMass l ρ := by
  have hr : 0 < radius l := by unfold radius; positivity
  obtain ⟨a,hs,hk,ha,hb,h0⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (ball_mem_nhds (0 : Point) hr)
  have h : 0 ≤ a := fun z => (hb ⟨z,rfl⟩).1
  have hm : 0 < ∫ z, a z :=
    ha.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hk h
      (show a 0 ≠ 0 by rw [h0]; exact one_ne_zero)
  let c := (∫ z, a z)⁻¹
  refine ⟨(fun _ => c) * a, contDiff_const.mul ha, hk.mul_left,
    fun z => mul_nonneg (inv_pos.mpr hm).le (h z), ?_, ?_⟩
  · simp only [Pi.mul_apply, integral_const_mul, c, inv_mul_cancel₀ hm.ne']
  · intro z hz
    exact hs (subset_closure (show a z ≠ 0 from fun h' => hz (by simp [h'])))

def kernel (l : ℕ) := Classical.choose (exists_unit l)

theorem kernel_spec (l : ℕ) : UnitMass l (kernel l) :=
  Classical.choose_spec (exists_unit l)

def mollify (f : Field) (l : ℕ) : Field :=
  kernel l ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

theorem apply (f : Field) (l : ℕ) (x : Point) :
    mollify f l x = ∫ z : Point, kernel l z * f (x-z) := rfl

private theorem add_invariant : (volume : Measure Point).IsAddLeftInvariant := by
  rw [Measure.volume_eq_prod]
  infer_instance

private theorem neg_invariant : (volume : Measure Point).IsNegInvariant := by
  constructor
  exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))).map_eq

theorem smooth (hf : FinReg n f) (l : ℕ) : SmoothPeriodic (mollify f l) := by
  let _ := add_invariant
  let _ := neg_invariant
  have h := kernel_spec l
  refine ⟨h.2.1.contDiff_convolution_left _ h.1 hf.cont.locallyIntegrable, ?_⟩
  intro x k
  rw [apply, apply]
  apply integral_congr_ae
  filter_upwards with z
  rw [add_sub_right_comm, hf.2]

theorem uniform (hf : FinReg n f) : Uniform (mollify f) f := by
  refine ⟨smooth hf, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuous_iff.mp
    (periodic_uniform hf.cont hf.2) _ (half_pos hε)
  filter_upwards [tendsto_radius.eventually (gt_mem_nhds hr)] with l hl
  intro x
  let _ := add_invariant
  let _ := neg_invariant
  have h := kernel_spec l
  rw [dist_comm]
  exact (dist_convolution_le (half_pos hε).le h.2.2.2.2 h.2.2.1 h.2.2.2.1
    hf.cont.aestronglyMeasurable (fun y hy => (hu ((mem_ball.mp hy).trans hl)).le)).trans_lt
    (half_lt_self hε)


theorem commute (hf : FinReg 1 f) (l : ℕ) (δ : ℝ) (i : Bool) :
    step δ i (mollify f l) = mollify (step δ i f) l := by
  have hk := kernel_spec l
  have hD := hf.1.continuous_fderiv (by simp)
  obtain ⟨A,hA,hb⟩ := periodic_bound hD (Quotient.periodic_fderiv hf.2)
  let F (x z : Point) := kernel l z * f (x-z)
  let D (x z : Point) := kernel l z • fderiv ℝ f (x-z)
  have hc (x : Point) : Continuous (F x) :=
    hk.1.continuous.mul (hf.cont.comp (continuous_const.sub continuous_id))
  have hD' (x : Point) : Continuous (D x) :=
    hk.1.continuous.smul (hD.comp (continuous_const.sub continuous_id))
  have hi : Integrable (kernel l) := hk.1.continuous.integrable_of_hasCompactSupport hk.2.1
  have hbd (z x : Point) : ‖D x z‖ ≤ ‖kernel l z‖ * A := by
    unfold D
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have ht (x z : Point) : HasFDerivAt (fun y => F y z) (D x z) x := by
    have hd : HasFDerivAt (fun y => f (y-z)) (fderiv ℝ f (x-z)) x := by
      simpa using! ((hf.diff one_pos (x-z)).hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z))
    exact hd.const_smul (kernel l z)
  funext x
  have hi' : Integrable (F x) :=
    (hc x).integrable_of_hasCompactSupport
      (hk.2.1.mul_right (f' := fun z => f (x-z)))
  have hiD : Integrable (D x) :=
    (hi.norm.mul_const A).mono' (hD' x).aestronglyMeasurable
      (Eventually.of_forall fun z => hbd z x)
  have hd : HasFDerivAt (mollify f l) (∫ z, D x z) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := D)
      (bound := fun z => ‖kernel l z‖ * A) (univ_mem : univ ∈ 𝓝 x)
      (Eventually.of_forall fun y => (hc y).aestronglyMeasurable) hi'
      (hD' x).aestronglyMeasurable (Eventually.of_forall fun z y _ => hbd z y)
      (hi.norm.mul_const A) (Eventually.of_forall fun z y _ => ht y z)
  rw [step, hd.fderiv, ContinuousLinearMap.integral_apply hiD]
  rfl

theorem commute_jet (hf : FinReg n f) (l : ℕ) (δ : ℝ)
    {w : Word} (hw : w.length ≤ n) :
    jet δ w (mollify f l) = mollify (jet δ w f) l := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.length_cons] at hw
    rw [jet, ih (by omega), jet, commute (hf.jet_reg (w := w) δ (by omega))]

theorem approx (hf : FinReg n f) : Approx n (mollify f) f := by
  refine ⟨hf, ?_⟩
  intro w hw
  simp_rw [fun l => commute_jet hf l 1 hw]
  exact uniform (hf.jet_reg (w := w) (m := 0) 1 (by simpa using hw))

private theorem enlarged {a : Field} (ha : SmoothPeriodic a)
    (h : ∀ x ∈ tsupport f, |a x| ≤ H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ x ∈ tsupport (mollify f l), |a x| ≤ H + ε := by
  obtain ⟨r, hr, hu⟩ := Metric.uniformContinuous_iff.mp
    (periodic_uniform ha.1.continuous ha.2) _ hε
  filter_upwards [tendsto_radius.eventually (gt_mem_nhds hr)] with l hl
  exact closure_minimal (fun x hx => by
    obtain ⟨z,hz,y,hy,rfl⟩ := support_convolution_subset
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) (f := kernel l) (g := f) hx
    have hd : dist (z+y) y < r := by
      rw [dist_eq_norm, add_sub_cancel_right]
      exact (mem_ball_zero_iff.mp ((kernel_spec l).2.2.2.2 hz)).trans hl
    have hh := (hu hd).le
    rw [Real.dist_eq] at hh
    change |a (z+y)| ≤ H + ε
    have h' := h y (subset_closure hy)
    calc
      |a (z+y)| = |a y + (a (z+y) - a y)| := by rw [add_sub_cancel]
      _ ≤ H + ε := (abs_add_le _ _).trans (add_le_add h' hh))
    (isClosed_le ha.1.continuous.abs continuous_const)

theorem margin {v : Field} (hv : SmoothPeriodic v) (hm : Margin δ v f H)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in atTop, Margin δ v (mollify f l) (H+ε) := by
  have h : ∀ᶠ l in atTop, ∀ w ∈ words 6, w ≠ [] → ∀ x ∈ tsupport (mollify f l),
      |jet δ w v x| ≤ H + ε := by
    apply (eventually_all_finset _).mpr
    intro w hw
    by_cases hu : w = []
    · exact Eventually.of_forall fun _ hn => (hn hu).elim
    · exact (enlarged (jet_reg hv _ _) (hm w hu (mem_words.mp hw)) hε).mono
        fun _ hh _ => hh
  exact h.mono fun _ hl w hw hlen => hl w (mem_words.mpr hlen) hw

end GsqgSingular.GlobalEnergy.Mollifier
