/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.SharpTrainOptimal
public import GsqgSingular.SharpTrainInterpolation

@[expose] public section

/-!
# A continuation test using the noncollinear part of the cubic bound

For a finite maximal time the order-three energy is positive on the
entire half-open interval. Only there, or on closed intervals with the
same positivity hypothesis, do we use the quotient defining the
effective control. Both divergence tests concern a single solution.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace GsqgSingular.SharpTrain
open Galerkin

variable {α S T t s c : ℝ} {f : Field} {θ : Path} {u : Velocity}

def effective (α : ℝ) (f : Field) : ℝ :=
  (wiener α f).toReal - defect α (fourier f) / hsEnergy 3 (fourier f)

theorem effective_bounds (ha : 1 < α) (hu : α ≤ 2)
    (hf : SmoothPeriodic f) (he : 0 < hsEnergy 3 (fourier f)) :
    0 ≤ effective α f ∧ effective α f ≤ (wiener α f).toReal := by
  have hd := defect_bounds ha hu (Synthesis.moments hf)
  rw [effective, ← Wiener.tsum_eq ha hu hf]
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ he).mpr hd.2), sub_le_self _ (div_nonneg hd.1 he.le)⟩

theorem defect_continuous (ha : 1 < α) (hu : α ≤ 2) (h : UniformDecay.Regular S θ) :
    ContinuousOn (fun r => defect α (fourier (θ r))) (Icc 0 S) := by
  obtain ⟨B,hB,hb⟩ := h.bound 2
  obtain ⟨D,hD,hd⟩ := h.bound (2*3)
  obtain ⟨C,hC⟩ := h.envelope_bound 0
  have hz : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr h.positive.le
  have h₁ (k : Mode) (r : ℝ) (hr : r ∈ Icc 0 S) :
      freq k ^ α * ‖fourier (θ r) k‖ ≤ B k :=
    (mul_le_mul_of_nonneg_right (Wiener.power_le ha hu k) (norm_nonneg _)).trans (hb k r hr)
  have h₂ (k : Mode) (r : ℝ) (hr : r ∈ Icc 0 S) :
      hsWeight 3 k * ‖fourier (θ r) k‖^2 ≤ D k * C := by
    have hw := (mul_le_mul_of_nonneg_right (Rate.weight_le 3 k)
      (norm_nonneg _)).trans (hd k r hr)
    have hn := (Decay.norm_fourier_le (θ r) k).trans (hC r hr)
    rw [sq, ← mul_assoc]
    exact mul_le_mul hw hn (norm_nonneg _)
      ((mul_nonneg (Triad.weight_nonneg _ _) (norm_nonneg _)).trans hw)
  have hb₀ (k : Mode) : 0 ≤ B k :=
    (mul_nonneg (Wiener.power_nonneg α k) (norm_nonneg _)).trans (h₁ k 0 hz)
  have hd₀ (k : Mode) : 0 ≤ D k * C :=
    (mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _)).trans (h₂ k 0 hz)
  refine continuousOn_tsum (f := fun z : Mode × Mode => fun r =>
    collinear α (fourier (θ r)) z.1 z.2) ?_ (hB.mul_of_nonneg (hD.mul_right C) hb₀ hd₀) ?_
  · rintro ⟨x,y⟩
    by_cases hw : wedge x y = 0
    · simp only [collinear, hw, ite_true, mass]
      exact (continuousOn_const.mul (h.coeff_smooth x).continuousOn.norm).mul
        (continuousOn_const.mul ((h.coeff_smooth y).continuousOn.norm.pow 2))
    · simp only [collinear, ite_eq_right hw]
      exact continuousOn_const
  · rintro ⟨x,y⟩ r hr
    have hc := collinear_le α (fourier (θ r)) x y
    rw [Real.norm_of_nonneg hc.1]
    exact hc.2.trans (mul_le_mul (h₁ x r hr) (h₂ y r hr)
      (mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _)) (hb₀ x))

theorem effective_continuous (ha : 1 < α) (hu : α ≤ 2) (h : Solves α f S θ u)
    (he : ∀ r ∈ Icc 0 S, 0 < hsEnergy 3 (fourier (θ r))) :
    ContinuousOn (fun r => effective α (θ r)) (Icc 0 S) := by
  have hr : UniformDecay.Regular S θ := ⟨h.positive, h.smooth, h.periodic⟩
  exact (Wiener.continuousOn ha hu hr).sub
    ((defect_continuous ha hu hr).div (h.hs_continuous 3) (fun r hr => (he r hr).ne'))

theorem effective_rate (ha : 1 < α) (hu : α ≤ 2)
    (hf : SmoothPeriodic f) (he : 0 < hsEnergy 3 (fourier f)) :
    |energyRate α 3 (fourier f)| ≤ 3 * effective α f * hsEnergy 3 (fourier f) := by
  rw [effective, mul_assoc, sub_mul, div_mul_cancel₀ _ he.ne', ← Wiener.tsum_eq ha hu hf]
  exact refined ha hu (Synthesis.moments hf) (Synthesis.fourier_symmetric _)

theorem effective_integral (ha : 1 < α) (hu : α ≤ 2) (h : Solves α f S θ u)
    (he : ∀ r ∈ Icc 0 S, 0 < hsEnergy 3 (fourier (θ r))) :
    hsEnergy 3 (fourier (θ S)) ≤ hsEnergy 3 (fourier f) *
      Real.exp (3 * ∫ r in (0:ℝ)..S, effective α (θ r)) := by
  have hc := effective_continuous ha hu h he
  have hg := Lifetime.gronwall h.positive.le (h.hs_continuous 3)
    ((continuousOn_const (c := (3:ℝ))).mul hc) (by
      intro r hr
      have hr' := Ioo_subset_Icc_self hr
      exact ⟨_, (h.hs_derivative 3 hr').hasDerivAt (Icc_mem_nhds hr.1 hr.2),
        (le_abs_self _).trans (effective_rate ha hu (Lifetime.slice h hr') (he r hr'))⟩)
  simp only [Pi.mul_apply, h.initial, intervalIntegral.integral_const_mul] at hg
  exact hg

private theorem wiener_diverges (ha : 1 < α) (hu : α < 2)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T) : Diverges α θ T :=
  Lifetime.maximal_divergence (Stability.unique_closed ha hu.le) (uniformDuration ha hu.le)
    (Lifetime.integral_control ha hu.le (energyEstimate ha hu.le 4)) hm hT

private theorem energy_positive (ha : 1 < α) (hu : α < 2)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T) (ht : t ∈ Ico 0 T) :
    0 < hsEnergy 3 (fourier (θ t)) := by
  have h := Wiener.h3_rate_sharp ha hu hm hT (wiener_diverges ha hu hm hT) ht
  by_contra! hn
  rw [Real.sqrt_eq_zero_of_nonpos hn, mul_zero] at h
  exact (not_le_of_gt zero_lt_one) h

private theorem lifted_continuous (h : Solves α f S θ u)
    (he : ∀ r ∈ Icc 0 S, 0 < hsEnergy 3 (fourier (θ r))) :
    ContinuousOn (fun r => lifted α (θ r)) (Icc 0 S) :=
  (h.hs_continuous 3).rpow_const (fun r hr => Or.inl (he r hr).ne')

private theorem lifted_derivative (ha : 1 < α) (hu : α ≤ 2) (h : Solves α f S θ u)
    (ht : t ∈ Ioo 0 S) (he : 0 < hsEnergy 3 (fourier (θ t))) :
    ∃ d, HasDerivAt (fun r => lifted α (θ r)) d t ∧
      d ≤ (1+α) * effective α (θ t) * lifted α (θ t) := by
  have hi := Ioo_subset_Icc_self ht
  have hd := (h.hs_derivative 3 hi).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hb := (le_abs_self _).trans (effective_rate ha hu (Lifetime.slice h hi) he)
  have hp : 0 < slopeExponent α := by unfold slopeExponent; linarith
  refine ⟨_, hd.rpow_const (p := slopeExponent α) (Or.inl he.ne'), ?_⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hp.le)
    (Real.rpow_nonneg he.le (slopeExponent α - 1))).trans_eq ?_
  rw [Real.rpow_sub he, Real.rpow_one, lifted]
  unfold slopeExponent
  field_simp

private theorem lifted_nonneg (α : ℝ) (f : Field) : 0 ≤ lifted α f :=
  Real.rpow_nonneg (tsum_nonneg (fun k =>
    mul_nonneg (Triad.weight_nonneg 3 k) (sq_nonneg _))) _

private theorem lifted_integral (ha : 1 < α) (hu : α ≤ 2) (h : Solves α f S θ u)
    (he : ∀ r ∈ Icc 0 S, 0 < hsEnergy 3 (fourier (θ r))) :
    lifted α (θ S) ≤ lifted α f *
      Real.exp ((1+α) * ∫ r in (0:ℝ)..S, effective α (θ r)) := by
  have hc := effective_continuous ha hu h he
  have hg := Lifetime.gronwall h.positive.le (lifted_continuous h he)
    ((continuousOn_const (c := 1+α)).mul hc)
    (fun r hr => lifted_derivative ha hu h hr (he r (Ioo_subset_Icc_self hr)))
  simp only [Pi.mul_apply, h.initial, intervalIntegral.integral_const_mul] at hg
  exact hg

private theorem control_lifted (ha : 1 < α) (hu : α < 2) (h : Solves α f S θ u)
    (ht : t ∈ Icc 0 S) (he : 0 < hsEnergy 3 (fourier (θ t))) :
    (wiener α (θ t)).toReal ≤ cost α (scalarSq f) * Real.sqrt (lifted α (θ t)) := by
  rw [show scalarSq f = scalarSq (θ t) from (h.l2_eq ht).symm]
  exact interpolation ha hu (Lifetime.slice h ht) he

private theorem cost_nonneg (hu : α < 2) (hm : Maximal α f θ u) :
    0 ≤ cost α (scalarSq f) := by
  have hp : ENNReal.ofReal 0 < lifetime α f := by simpa using hm.positive
  obtain ⟨b,hb,hb'⟩ := Lifetime.lt_lifetime_iff.mp hp
  have h := hm.solves b hb (hm.extendible b hb')
  have hf := Lifetime.slice h (left_mem_Icc.mpr hb.le)
  rw [h.initial] at hf
  have hL : 0 ≤ scalarSq f := HasSum.nonneg (fun _ => sq_nonneg _) (scalar_sum hf)
  have hd := sub_pos.mpr hu
  unfold cost
  positivity

/-- On the full half-open interval the order-three energy raised to
(1+α)/6 grows at least as fast as the reciprocal remaining time. -/
theorem reciprocal (ha : 1 < α) (hu : α < 2)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T) (ht : t ∈ Ico 0 T) :
    1 ≤ (1+α) * cost α (scalarSq f) / 2 * (T - t) * Real.sqrt (lifted α (θ t)) := by
  have hp := ht.1.trans_lt ht.2
  have hsol (b : ℝ) (hb : 0 < b) (hbT : b < T) : Solves α f b θ u :=
    hm.solves b hb (((ENNReal.ofReal_lt_ofReal_iff hp).mpr hbT).trans_eq hT.symm)
  have hr (b : ℝ) (hb : 0 < b) (hbT : b < T) : UniformDecay.Regular b θ := by
    have h := hsol b hb hbT
    exact ⟨hb,h.smooth,h.periodic⟩
  have hK := cost_nonneg hu hm
  have hα : 0 < 1 + α := by linarith
  refine RateLower.scalar (E := fun r => lifted α (θ r)) (mul_nonneg hα.le hK)
    (fun b hb hbT => lifted_continuous (hsol b hb hbT)
      (fun r h => energy_positive ha hu hm hT ⟨h.1, h.2.trans_lt hbT⟩))
    (fun _ _ => lifted_nonneg _ _) ?_ ?_ ht
  · intro r hrt
    obtain ⟨b,hrb,hbT⟩ := exists_between hrt.2
    have h := hsol b (hrt.1.trans hrb) hbT
    have hi : r ∈ Icc 0 b := ⟨hrt.1.le,hrb.le⟩
    have he := energy_positive ha hu hm hT (show r ∈ Ico 0 T from ⟨hrt.1.le,hrt.2⟩)
    obtain ⟨d,hd,hd'⟩ := lifted_derivative ha hu.le h ⟨hrt.1,hrb⟩ he
    have hw := (effective_bounds ha hu.le (Lifetime.slice h hi) he).2.trans
      (control_lifted ha hu h hi he)
    refine ⟨d, hd, hd'.trans ?_⟩
    rw [mul_assoc (1+α) (cost _ _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hα.le) (lifted_nonneg _ _)
  · intro r hrt M
    obtain ⟨b,hb,hM⟩ := Wiener.arbitrarily_large ha hu.le hp hr
      (wiener_diverges ha hu hm hT) hrt.2 (cost α (scalarSq f) * M)
    rw [max_eq_right hrt.1] at hb
    have h := hsol b (hrt.1.trans_lt hb.1) hb.2
    have he := energy_positive ha hu hm hT (show b ∈ Ico 0 T from ⟨h.positive.le,hb.2⟩)
    have hw := control_lifted ha hu h (right_mem_Icc.mpr h.positive.le) he
    exact ⟨b,hb,lt_of_mul_lt_mul_left (hM.trans_le hw) hK⟩

/-- The noncollinear control has peaks with coefficient arbitrarily
close to 2/(1+α) in every terminal subinterval. -/
theorem effective_peak (ha : 1 < α) (hu : α < 2)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T)
    (hc : c < 2 / (1+α)) (hs : s ∈ Ico 0 T) :
    ∃ r ∈ Ioo s T, c < (T-r) * effective α (θ r) := by
  have hp := hs.1.trans_lt hs.2
  have hsol (b : ℝ) (hb : 0 < b) (hbT : b < T) : Solves α f b θ u :=
    hm.solves b hb (((ENNReal.ofReal_lt_ofReal_iff hp).mpr hbT).trans_eq hT.symm)
  have hd (r : ℝ) (hr : r ∈ Ioo 0 T) :
      ∃ d, HasDerivAt (fun t => lifted α (θ t)) d r ∧
        d ≤ (1+α) * effective α (θ r) * lifted α (θ r) := by
    obtain ⟨b,hrb,hbT⟩ := exists_between hr.2
    have h := hsol b (hr.1.trans hrb) hbT
    exact lifted_derivative ha hu.le h ⟨hr.1,hrb⟩
      (energy_positive ha hu hm hT ⟨hr.1.le,hr.2⟩)
  have hα : 0 < 1+α := by linarith
  obtain ⟨r,hr,h⟩ := RateLower.peak_scalar
    (E := fun r => lifted α (θ r)) (A := fun r => (1+α) * effective α (θ r))
    (fun b hb hbT => lifted_continuous (hsol b hb hbT)
      (fun _ h => energy_positive ha hu hm hT ⟨h.1,h.2.trans_lt hbT⟩))
    (fun _ _ => lifted_nonneg _ _) hd
    (fun _ ht => reciprocal ha hu hm hT ht) ((lt_div_iff₀ hα).mp hc) hs
  refine ⟨r,hr,lt_of_mul_lt_mul_right ?_ hα.le⟩
  linarith only [h]

/-- The logarithmic cost of approaching a finite maximal time. The integral
on each shorter interval is the ordinary integral of a continuous function. -/
theorem log_charge (ha : 1 < α) (hu : α < 2)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T) (ht : t ∈ Ioo 0 T) :
    let A := (1+α) * cost α (scalarSq f) / 2 * Real.sqrt (lifted α f)
    0 < A ∧
    (∀ r ∈ Icc 0 t, 0 < hsEnergy 3 (fourier (θ r)) ∧ wiener α (θ r) ≠ ⊤ ∧
      0 ≤ effective α (θ r) ∧ effective α (θ r) ≤ (wiener α (θ r)).toReal) ∧
    IntervalIntegrable (fun r => effective α (θ r)) volume 0 t ∧
    Real.log (1/(T-t)) ≤ Real.log A + ((1+α)/2) * ∫ r in (0:ℝ)..t, effective α (θ r) := by
  have h := hm.solves t ht.1 (((ENNReal.ofReal_lt_ofReal_iff
    (ht.1.trans ht.2)).mpr ht.2).trans_eq hT.symm)
  have he (r) (hr : r ∈ Icc 0 t) :=
    energy_positive ha hu hm hT (show r ∈ Ico 0 T from ⟨hr.1,hr.2.trans_lt ht.2⟩)
  have hc := effective_continuous ha hu.le h he
  have h₁ := reciprocal ha hu hm hT
    (show t ∈ Ico 0 T from ⟨ht.1.le,ht.2⟩)
  have h₂ := lifted_integral ha hu.le h he
  let K := (1+α) * cost α (scalarSq f) / 2
  let I := ∫ r in (0:ℝ)..t, effective α (θ r)
  have hk : 0 ≤ K := by
    have := cost_nonneg hu hm
    have hα : 0 < 1+α := by linarith
    unfold K
    positivity
  have hy := sub_pos.mpr ht.2
  have hr : Real.sqrt (lifted α (θ t)) ≤
      Real.sqrt (lifted α f) * Real.exp (((1+α)/2)*I) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (lifted_nonneg α f), sq (Real.exp _), ← Real.exp_add]
    exact h₂.trans_eq (by unfold I; congr 2; ring)
  have hh : 1/(T-t) ≤ K * Real.sqrt (lifted α f) * Real.exp (((1+α)/2)*I) := by
    rw [div_le_iff₀ hy]
    exact (h₁.trans (mul_le_mul_of_nonneg_left hr (by unfold K at hk; positivity))).trans_eq
      (by unfold K; ring)
  have hp := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hh) (Real.exp_pos _).le
  refine ⟨hp,?_,?_,?_⟩
  · intro r hr'
    have hf := Lifetime.slice h hr'
    exact ⟨he r hr', Wiener.finite ha hu.le hf, effective_bounds ha hu.le hf (he r hr')⟩
  · exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le ht.1.le])
  · have hl := Real.log_le_log (by positivity) hh
    rwa [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp] at hl

/-- Divergence for the actual noncollinear control, without assuming any
additional a priori norm divergence. -/
theorem divergence (ha : 1 < α) (hu : α < 2)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T) :
    Tendsto (fun t => ∫ r in (0:ℝ)..t, effective α (θ r)) (𝓝[<] T) atTop := by
  have hp := ENNReal.ofReal_pos.mp (hm.positive.trans_eq hT)
  refine tendsto_atTop.2 fun b => ?_
  let A := (1+α) * cost α (scalarSq f) / 2 * Real.sqrt (lifted α f)
  let R := Real.log A + ((1+α)/2)*b
  have hq : 0 < 1 / Real.exp R := by positivity
  filter_upwards [Ioo_mem_nhdsLT hp, Ioo_mem_nhdsLT (sub_lt_self T hq)] with t ht hsmall
  have hy := sub_pos.mpr ht.2
  have hshort : T - t < 1 / Real.exp R := by linarith only [hsmall.1]
  have hr : Real.exp R ≤ 1 / (T-t) := by
    rw [le_div_iff₀ hy, mul_comm]
    exact ((lt_div_iff₀ (Real.exp_pos _)).mp hshort).le
  have hl := Real.log_le_log (Real.exp_pos _) hr
  rw [Real.log_exp] at hl
  have hhi := (log_charge ha hu hm hT ht).2.2.2
  unfold R A at hl
  have hα : 0 < (1+α)/2 := by linarith
  apply le_of_mul_le_mul_left _ hα
  linarith only [hl,hhi]

/-- Extended nonnegative time integral on the half-open interval. -/
def charge (α : ℝ) (θ : Path) (T : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ico 0 T, ENNReal.ofReal (effective α (θ r))

theorem charge_diverges (ha : 1 < α) (hu : α < 2)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T) :
    charge α θ T = ⊤ := by
  by_contra hfin
  have hp := ENNReal.ofReal_pos.mp (hm.positive.trans_eq hT)
  have hi : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT hp
  obtain ⟨t,ht,hbig⟩ := (hi.and ((divergence ha hu hm hT).eventually
    (eventually_gt_atTop (charge α θ T).toReal))).exists
  have h := hm.solves t ht.1 (((ENNReal.ofReal_lt_ofReal_iff hp).mpr ht.2).trans_eq hT.symm)
  have hh := (log_charge ha hu hm hT ht).2.1
  have hc := effective_continuous ha hu.le h (fun _ hr => (hh _ hr).1)
  have he : ENNReal.ofReal (∫ r in (0:ℝ)..t, effective α (θ r)) = charge α θ t := by
    rw [intervalIntegral.integral_of_le ht.1.le, ← integral_Icc_eq_integral_Ioc,
      integral_Icc_eq_integral_Ico, charge]
    apply ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ico_subset_Icc_self)
    filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
    exact (hh r (Ico_subset_Icc_self hr)).2.2.1
  have hl : charge α θ t ≤ charge α θ T := lintegral_mono_set (Ico_subset_Ico_right ht.2.le)
  apply (not_lt_of_ge hl)
  rw [← he, ← ENNReal.ofReal_toReal hfin]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hbig)).mpr hbig

/-- If a nonzero mean-zero solution is smooth before T, finiteness of
the noncollinear charge is equivalent to smooth existence through T. -/
theorem continuation_iff (ha : 1 < α) (hu : α < 2) (hf : Datum f) (hn : f ≠ 0)
    (hm : Maximal α f θ u) (hp : 0 < T) (hs : ENNReal.ofReal T ≤ lifetime α f) :
    ExistsThrough α f T ↔ charge α θ T ≠ ⊤ := by
  rw [Lifetime.closed_iff hm hp]
  constructor
  · intro ht
    have h := hm.solves T hp ht
    have hr : UniformDecay.Regular T θ := ⟨hp,h.smooth,h.periodic⟩
    unfold charge
    refine ne_of_lt ((setLIntegral_mono' measurableSet_Ico
      (g := fun r => wiener α (θ r)) ?_).trans_lt (Wiener.lintegral_ne_top ha hu.le hr).lt_top)
    intro r hr'
    have hi := Ico_subset_Icc_self hr'
    have hk := Lifetime.slice h hi
    have hpos := Hamiltonian.positive hu.le hf.regular hf.mean_zero hn
    rw [← Hamiltonian.conserved hu.le h hi] at hpos
    have hmul := (defect_pos ha hu.le hk hpos).trans_le
      (defect_bounds ha hu.le (Synthesis.moments hk)).2
    have hw : 0 ≤ control α (fourier (θ r)) :=
      tsum_nonneg (fun k => mul_nonneg (Wiener.power_nonneg _ _) (norm_nonneg _))
    have he := pos_of_mul_pos_right hmul hw
    exact (ENNReal.ofReal_le_ofReal (effective_bounds ha hu.le hk he).2).trans_eq
      (ENNReal.ofReal_toReal (Wiener.finite ha hu.le hk))
  · intro hfin
    exact lt_of_le_of_ne hs (fun he => hfin (charge_diverges ha hu hm he.symm))

end GsqgSingular.SharpTrain
