/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.SharpTrainCriticalFrequency
public import GsqgSingular.SharpTrainCriticalScalar

@[expose] public section

/-!
# Lower bounds on the critical Sobolev norm before finite maximal time

The estimates hold on an actual smooth solution. They require only
the equation and finiteness of its maximal time. In particular, the
moving cutoff uses the conserved scalar square mean.
-/

noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology ENNReal
namespace GsqgSingular.SharpTrain

variable {α S T t s b : ℝ} {f : Field} {θ : Path} {u : Velocity}

/-- Accumulated critical norm. Interval integrability strictly before the
maximal time is included in critical_regular. -/
def criticalIntegral (α : ℝ) (θ : Path) (t : ℝ) :=
  ∫ r in (0:ℝ)..t, critical α (θ r)

theorem critical_regular (hu : α ≤ 2) (hm : Maximal α f θ u)
    (hT : lifetime α f = ENNReal.ofReal T) (ht : t ∈ Ioo 0 T) :
    (∀ r ∈ Icc 0 t, Summable (fun k => criticalWeight α k * ‖fourier (θ r) k‖^2)) ∧
    ContinuousOn (fun r => critical α (θ r)) (Icc 0 t) ∧
    IntervalIntegrable (fun r => critical α (θ r)) volume 0 t ∧
    HasDerivAt (criticalIntegral α θ) (critical α (θ t)) t := by
  obtain ⟨b,htb,hb⟩ := exists_between ht.2
  have hp := ht.1.trans htb
  have h := hm.solves b hp (((ENNReal.ofReal_lt_ofReal_iff (hp.trans hb)).mpr hb).trans_eq hT.symm)
  have hc := critical_continuous hu (show UniformDecay.Regular b θ from ⟨hp,h.smooth,h.periodic⟩)
  have hl := hc.mono (Icc_subset_Icc_right htb.le)
  have hi : IntervalIntegrable (fun r => critical α (θ r)) volume 0 t :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le ht.1.le])
  refine ⟨fun r hr => critical_summable hu (Lifetime.slice h (Icc_subset_Icc_right htb.le hr)),
    hl,hi,?_⟩
  exact intervalIntegral.integral_hasDerivAt_right hi
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ⟨ht.1,htb⟩)
    (hc.continuousAt (Icc_mem_nhds ht.1 htb))

private theorem critical_log_lower (ha : 1 < α) (hu : α < 2)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T) (ht : t ∈ Ioo 0 T) :
    criticalSlope α * logTime T t ≤ log (normThree (θ t)) +
      criticalSlope α * log ((1+α) * cost α (scalarSq f) / 2) := by
  let K := (1+α) * cost α (scalarSq f) / 2
  have hY := ((log_charge ha hu hm hT ht).2.1 t (right_mem_Icc.mpr ht.1.le)).1
  have ht' := sub_pos.mpr ht.2
  have h : 1/(T-t) ≤ K * √(lifted α (θ t)) := by
    rw [div_le_iff₀ ht',mul_right_comm]
    exact reciprocal ha hu hm hT ⟨ht.1.le,ht.2⟩
  have hL : 0 < lifted α (θ t) := rpow_pos_of_pos hY _
  have hk := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h) (sqrt_nonneg _)
  have hl := log_le_log (by positivity) h
  rw [log_mul hk.ne' (sqrt_pos.2 hL).ne',log_sqrt hL.le,lifted,log_rpow hY] at hl
  refine (mul_le_mul_of_nonneg_left hl (criticalSlope_pos ha).le).trans_eq ?_
  rw [normThree,log_sqrt hY.le]
  have hα : 0 < 1+α := by linarith
  unfold K criticalSlope slopeExponent
  field_simp
  ring

private theorem critical_differential (ha : 1 < α) (hu : α < 2)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T) (ht : t ∈ Ioo 0 T) :
    ∃ d, HasDerivAt (fun x => log (normThree (θ x))) d t ∧
      HasDerivAt (criticalIntegral α θ) (critical α (θ t)) t ∧
      ∀ z : ℝ, 0 ≤ z → criticalSlope α * z ≤ log (normThree (θ t)) →
        d ≤ criticalFactor α * critical α (θ t) *
          √(log (normThree (θ t)) - criticalSlope α * z + criticalPad α) +
            criticalRemainder α (scalarSq f) * exp z := by
  obtain ⟨b,htb,hb⟩ := exists_between ht.2
  have hp := ht.1.trans htb
  have h := hm.solves b hp (((ENNReal.ofReal_lt_ofReal_iff (hp.trans hb)).mpr hb).trans_eq hT.symm)
  have hr : t ∈ Icc 0 b := ⟨ht.1.le,htb.le⟩
  have he := ((log_charge ha hu hm hT ht).2.1 t (right_mem_Icc.mpr ht.1.le)).1
  have hd := (h.hs_derivative 3 hr).hasDerivAt (Icc_mem_nhds ht.1 htb)
  have hy : 0 < normThree (θ t) := sqrt_pos.2 he
  refine ⟨_,(hd.sqrt he.ne').log hy.ne',(critical_regular hu.le hm hT ht).2.2.2,?_⟩
  intro z hz hzf
  rw [show scalarSq f = scalarSq (θ t) from (h.l2_eq hr).symm]
  refine le_trans ?_ (moving_annulus ha hu (Lifetime.slice h hr) hy hz hzf)
  rw [← div_mul_eq_div_div,mul_assoc,← sq,sq_sqrt he.le,div_le_iff₀ (by positivity)]
  exact ((le_abs_self _).trans (h.hs_rate_three ha hu.le hr)).trans_eq (by ring)

private def delayed (x : ℝ) := x-2*log x

private theorem delayed_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ delayed x := by
  have h := log_le_sub_one_of_pos (show 0 < x/2 by positivity)
  rw [log_div hx.ne' (by norm_num : (2:ℝ) ≠ 0)] at h
  unfold delayed
  linarith only [h,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem delayed_exp (ht : t < T) (hx : 0 < logTime T t) :
    exp (delayed (logTime T t)) = 1/(T-t) / (logTime T t)^2 := by
  rw [delayed,exp_sub,two_mul,exp_add,exp_log hx,← sq,logTime,exp_log
    (one_div_pos.mpr (sub_pos.mpr ht))]

private theorem prepare (ha : 1 < α) (hu : α < 2)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T) :
    ∃ M, 1 ≤ M ∧ criticalPad α ≤ M ∧ ∀ᶠ t in 𝓝[<] T,
      t ∈ Ioo 0 T ∧ 1 ≤ logTime T t ∧
      criticalSlope α * logTime T t ≤ log (normThree (θ t)) + M ∧
      criticalSlope α * delayed (logTime T t) ≤ log (normThree (θ t)) := by
  let C := criticalSlope α * log ((1+α) * cost α (scalarSq f) / 2)
  let M := max C (max 1 (criticalPad α))
  have hr := criticalSlope_pos ha
  have hp := ENNReal.ofReal_pos.mp (hm.positive.trans_eq hT)
  have hi := logTime_tendsto T
  refine ⟨M,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),?_⟩
  filter_upwards [Ioo_mem_nhdsLT hp,hi.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp hi).eventually_ge_atTop (C/(2*criticalSlope α))] with t ht hx hL
  have h := critical_log_lower ha hu hm hT ht
  refine ⟨ht,hx,h.trans (add_le_add_right (show C ≤ M from le_max_left _ _) _),?_⟩
  change C/(2*criticalSlope α) ≤ log (logTime T t) at hL
  have hl := (div_le_iff₀ (by positivity)).mp hL
  unfold C at hl
  unfold delayed
  linarith only [hl,h]

/-- A quantitative lower bound with an additive constant depending on
the exponent and the trajectory. -/
theorem critical_lower (ha : 1 < α) (hu : α < 2)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T) :
    ∃ C, ∀ᶠ t in 𝓝[<] T, criticalConstant α * √(logTime T t) ≤ criticalIntegral α θ t + C := by
  obtain ⟨M,hM,hm',hs⟩ := prepare ha hu hm hT
  let H (t : ℝ) := √(log (normThree (θ t)) + M)
  have hr := criticalSlope_pos ha
  have hk := criticalFactor_pos hu
  have hd := criticalRemainder_pos hu (scalarSq f)
  refine terminal_lower (T := T) (H := H) (Y := fun t => critical α (θ t)) hr hk hd.le ?_
  filter_upwards [hs] with t ht
  obtain ⟨hi,hx,hL,hZ⟩ := ht
  have hz := delayed_nonneg (zero_lt_one.trans_le hx)
  have hy := (mul_nonneg hr.le hz).trans hZ
  have hh : 1 ≤ log (normThree (θ t)) + M := by linarith only [hM,hy]
  have h₁ : 1 ≤ H t := by simpa only [sqrt_one] using sqrt_le_sqrt hh
  obtain ⟨d,hd₁,hd₂,hd₃⟩ := critical_differential ha hu hm hT hi
  refine ⟨sqrt_le_sqrt hL,_,(hd₁.add_const M).sqrt (zero_lt_one.trans_le hh).ne',hd₂,?_⟩
  have hp := zero_lt_one.trans_le h₁
  have hh' := hd₃ 0 le_rfl (by simpa only [mul_zero] using hy)
  rw [mul_zero,sub_zero,exp_zero,mul_one] at hh'
  have hcrit := mul_nonneg hk.le (critical_nonneg α (θ t))
  have h₂ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt
    (add_le_add_right hm' (log (normThree (θ t))))) hcrit
  change 2 * (d / (2*H t)) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  dsimp only [H] at h₁ ⊢
  linarith only [hh',h₂,mul_le_mul_of_nonneg_left h₁ hd.le]

private theorem root_bound {H d r k y D x w : ℝ} (hH : 1 ≤ H)
    (hr : 0 < r) (hD : 0 ≤ D) (hx : 1 ≤ x) (hw : 0 < w)
    (hd : d ≤ k*y*H + D*(w/x^2)) :
    2*((d-r*(w-2*(w/x)))/(2*H)) + r*w/H ≤ k*y + (D+2*r)*w/x := by
  have hh := zero_lt_one.trans_le hH
  have hp := zero_lt_one.trans_le hx
  have hl := div_le_div_of_nonneg_left hw.le hp (show x ≤ x^2 by nlinarith)
  rw [show 2*((d-r*(w-2*(w/x)))/(2*H)) + r*w/H = (d+2*r*(w/x))/H by
    field_simp; ring, div_le_iff₀ hh,mul_div_assoc (D+2*r)]
  linarith only [hd,mul_le_mul_of_nonneg_left hl hD,mul_le_mul_of_nonneg_left hH
    (show 0 ≤ (D+2*r)*(w/x) by positivity)]

/-- The moving logarithmic energy and the drift produced by the
lower cutoff, on a full terminal interval. -/
theorem root_motion (ha : 1 < α) (hu : α < 2)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T) :
    ∃ H : ℝ → ℝ, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ t in 𝓝[<] T, 0 < H t ∧
      ∃ d, HasDerivAt H d t ∧ HasDerivAt (criticalIntegral α θ) (critical α (θ t)) t ∧
        2*d + criticalSlope α * (1/(T-t))/H t ≤
        criticalFactor α * critical α (θ t) + D*(1/(T-t))/logTime T t := by
  obtain ⟨M,hM,hm',hs⟩ := prepare ha hu hm hT
  let H (t : ℝ) := √(log (normThree (θ t)) - criticalSlope α * delayed (logTime T t) + M)
  have hr := criticalSlope_pos ha
  have hk := criticalFactor_pos hu
  have hD := criticalRemainder_pos hu (scalarSq f)
  refine ⟨H,criticalRemainder α (scalarSq f) + 2*criticalSlope α,by positivity,?_⟩
  filter_upwards [hs] with t ht
  obtain ⟨hi,hx,_,hz⟩ := ht
  have hp := zero_lt_one.trans_le hx
  have h₁ : 1 ≤ log (normThree (θ t)) - criticalSlope α * delayed (logTime T t) + M :=
    by linarith only [hz,hM]
  have hH : 1 ≤ H t := by simpa only [sqrt_one] using sqrt_le_sqrt h₁
  have hx' := logTime_derivative hi.2
  have hz' := hx'.sub ((hx'.log hp.ne').const_mul 2)
  obtain ⟨d,hd₁,hd₂,hd₃⟩ := critical_differential ha hu hm hT hi
  have h' := ((hd₁.sub (hz'.const_mul (criticalSlope α))).add_const M).sqrt
    (zero_lt_one.trans_le h₁).ne'
  refine ⟨zero_lt_one.trans_le hH,_,h',hd₂,?_⟩
  refine root_bound hH hr hD.le hx (one_div_pos.mpr (sub_pos.mpr hi.2)) ?_
  have hle := hd₃ _ (delayed_nonneg hp) hz
  rw [delayed_exp hi.2 hp] at hle
  exact hle.trans (add_le_add (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (add_le_add_right hm' _)) (mul_nonneg hk.le (critical_nonneg α _))) le_rfl)

private theorem weighted_limsup (ha : 1 < α) (hu : α < 2)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T)
    (hb : b < 2*criticalConstant α) :
    ¬∀ᶠ t in 𝓝[<] T, criticalIntegral α θ t ≤ b * √(logTime T t) := by
  obtain ⟨H,D,hD,hd⟩ := root_motion ha hu hm hT
  exact terminal_limsup (H := H) (Y := fun t => critical α (θ t)) (criticalSlope_pos ha)
    (criticalFactor_pos hu) hD hd hb

private theorem late_witness {q : ℝ → ℝ}
    (h : ¬∀ᶠ t in 𝓝[<] T, q t ≤ b * √(logTime T t)) (hs : s < T) :
    ∃ t ∈ Ioo s T, 1 ≤ logTime T t ∧ b * √(logTime T t) < q t := by
  by_contra! hn
  apply h
  filter_upwards [Ioo_mem_nhdsLT hs,(logTime_tendsto T).eventually_ge_atTop 1] with t ht hx
  exact hn t ht hx

/-- The integrated ratio has upper limit at least twice the coefficient
in the all-times square-root lower bound. -/
theorem critical_limsup (ha : 1 < α) (hu : α < 2)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T)
    (hb : b < 2*criticalConstant α) (hs : s ∈ Ico 0 T) :
    ∃ t ∈ Ioo s T, 1 ≤ logTime T t ∧
      b * √(logTime T t) < criticalIntegral α θ t :=
  late_witness (weighted_limsup ha hu hm hT hb) hs.2

/-- Arbitrarily late pointwise peaks of the critical Sobolev norm. -/
theorem critical_peak (ha : 1 < α) (hu : α < 2)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T)
    (hb : b < criticalConstant α) (hs : s ∈ Ico 0 T) :
    ∃ t ∈ Ioo s T, 1 ≤ logTime T t ∧
      b < (T-t)*√(logTime T t)*critical α (θ t) := by
  have hd : ∀ᶠ t in 𝓝[<] T, HasDerivAt (criticalIntegral α θ) (critical α (θ t)) t := by
    filter_upwards [Ioo_mem_nhdsLT (hs.1.trans_lt hs.2)] with t ht
    exact (critical_regular hu.le hm hT ht).2.2.2
  by_contra! hn
  apply terminal_peak (criticalConstant α) hd (fun _ h => weighted_limsup ha hu hm hT h) hb
  filter_upwards [Ioo_mem_nhdsLT hs.2,(logTime_tendsto T).eventually_ge_atTop 1] with t ht hx
  exact hn t ht hx

theorem critical_diverges (ha : 1 < α) (hu : α < 2)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T) :
    Tendsto (criticalIntegral α θ) (𝓝[<] T) atTop := by
  obtain ⟨C,hC⟩ := critical_lower ha hu hm hT
  have hp := criticalConstant_pos ha hu
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hC,(tendsto_sqrt_atTop.comp (logTime_tendsto T)).eventually_ge_atTop
    ((b+C)/criticalConstant α)] with t ht hs
  change (b+C)/criticalConstant α ≤ √(logTime T t) at hs
  linarith only [ht,(div_le_iff₀ hp).mp hs]


/-- Extended nonnegative integral on the entire half-open interval. -/
def criticalCharge (α : ℝ) (θ : Path) (T : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ico 0 T, ENNReal.ofReal (critical α (θ r))

theorem critical_charge_top (ha : 1 < α) (hu : α < 2)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T) :
    criticalCharge α θ T = ⊤ := by
  by_contra hfin
  have hp := ENNReal.ofReal_pos.mp (hm.positive.trans_eq hT)
  have hi : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT hp
  obtain ⟨t,ht,hbig⟩ := (hi.and ((critical_diverges ha hu hm hT).eventually
    (eventually_gt_atTop (criticalCharge α θ T).toReal))).exists
  have hc := (critical_regular hu.le hm hT ht).2.1
  have he : ENNReal.ofReal (criticalIntegral α θ t) = criticalCharge α θ t := by
    rw [criticalIntegral,intervalIntegral.integral_of_le ht.1.le, ← integral_Icc_eq_integral_Ioc,
      integral_Icc_eq_integral_Ico, criticalCharge]
    apply ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ico_subset_Icc_self)
    exact Eventually.of_forall (fun _ => critical_nonneg α _)
  have hl : criticalCharge α θ t ≤ criticalCharge α θ T :=
    lintegral_mono_set (Ico_subset_Ico_right ht.2.le)
  apply (not_lt_of_ge hl)
  rw [← he, ← ENNReal.ofReal_toReal hfin]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hbig)).mpr hbig

/-- A solution smooth before T continues through T exactly when its
critical Sobolev norm has finite time integral. -/
theorem critical_iff (ha : 1 < α) (hu : α < 2)
    (hm : Maximal α f θ u) (hp : 0 < T) (hs : ENNReal.ofReal T ≤ lifetime α f) :
    ExistsThrough α f T ↔ criticalCharge α θ T ≠ ⊤ := by
  rw [Lifetime.closed_iff hm hp]
  constructor
  · intro ht
    have h := hm.solves T hp ht
    have hc := critical_continuous hu.le
      (show UniformDecay.Regular T θ from ⟨hp,h.smooth,h.periodic⟩)
    unfold criticalCharge
    have hi : IntegrableOn (fun r => critical α (θ r)) (Ico 0 T) volume :=
      hc.integrableOn_Icc.mono_set Ico_subset_Icc_self
    have he := ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (fun r => critical_nonneg α (θ r)))
    rw [← he]
    exact ENNReal.ofReal_ne_top
  · intro hfin
    exact lt_of_le_of_ne hs (fun he => hfin (critical_charge_top ha hu hm he.symm))


private theorem lower_real {c : ℝ} {y : ℝ≥0∞} (hc : 0 < c) (hy : y < ENNReal.ofReal c) :
    y.toReal < c := by
  apply (ENNReal.ofReal_lt_ofReal_iff hc).mp
  rwa [ENNReal.ofReal_toReal (hy.trans_le le_top).ne]

/-- Real-valued lower bound with an additive error converted to an
extended-real lower limit. The denominator is eventually positive. -/
theorem ratio_liminf {U V : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hv : Tendsto V (𝓝[<] T) atTop)
    (hh : ∃ C, ∀ᶠ t in 𝓝[<] T, c * V t ≤ U t + C) :
    ENNReal.ofReal c ≤ liminf (fun t => ENNReal.ofReal (U t / V t)) (𝓝[<] T) := by
  obtain ⟨C,hC⟩ := hh
  rw [Filter.le_liminf_iff]
  intro y hy
  have hp := sub_pos.mpr (lower_real hc hy)
  filter_upwards [hC,hv.eventually_gt_atTop 0,hv.eventually_gt_atTop (C/(c-y.toReal))]
    with t h₀ h₁ h₂
  have he : y.toReal < U t / V t := by
    rw [lt_div_iff₀ h₁]
    linarith only [h₀,(div_lt_iff₀ hp).mp h₂]
  have h := (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt he)).mpr he
  rw [ENNReal.ofReal_toReal (hy.trans_le le_top).ne] at h
  exact h

private theorem ratio_limsup {U : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hh : ∀ b < c, ¬∀ᶠ t in 𝓝[<] T, U t ≤ b) :
    ENNReal.ofReal c ≤ limsup (fun t => ENNReal.ofReal (U t)) (𝓝[<] T) := by
  rw [Filter.le_limsup_iff]
  intro y hy
  unfold Filter.Frequently
  intro h
  apply hh y.toReal (lower_real hc hy)
  filter_upwards [h] with t ht
  by_contra! hn
  apply ht
  have hl := (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hn)).mpr hn
  rwa [ENNReal.ofReal_toReal (hy.trans_le le_top).ne] at hl

/-- Extended limits do not presuppose boundedness of either ratio. -/
theorem critical_limits (ha : 1 < α) (hu : α < 2)
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T) :
    let q := fun t => ENNReal.ofReal (criticalIntegral α θ t / √(logTime T t))
    ENNReal.ofReal (criticalConstant α) ≤ liminf q (𝓝[<] T) ∧
    ENNReal.ofReal (2*criticalConstant α) ≤ limsup q (𝓝[<] T) ∧
    ENNReal.ofReal (criticalConstant α) ≤
      limsup (fun t => ENNReal.ofReal ((T-t)*√(logTime T t)*critical α (θ t))) (𝓝[<] T) := by
  have hp := criticalConstant_pos ha hu
  have ht := ENNReal.ofReal_pos.mp (hm.positive.trans_eq hT)
  have hv : Tendsto (fun t => √(logTime T t)) (𝓝[<] T) atTop :=
    tendsto_sqrt_atTop.comp (logTime_tendsto T)
  refine ⟨ratio_liminf hp hv (critical_lower ha hu hm hT),
    ratio_limsup (mul_pos (by norm_num : (0:ℝ) < 2) hp) ?_,ratio_limsup hp ?_⟩
  · intro b hb h
    apply weighted_limsup ha hu hm hT hb
    filter_upwards [h,hv.eventually_gt_atTop 0] with t ht hx
    exact (div_le_iff₀ hx).mp ht
  · have hd : ∀ᶠ t in 𝓝[<] T, HasDerivAt (criticalIntegral α θ) (critical α (θ t)) t := by
      filter_upwards [Ioo_mem_nhdsLT ht] with t hi
      exact (critical_regular hu.le hm hT hi).2.2.2
    exact fun _ hb => terminal_peak _ hd (fun _ h => weighted_limsup ha hu hm hT h) hb

end GsqgSingular.SharpTrain
