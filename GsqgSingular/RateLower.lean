/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.ActualBound
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-!
# A quantitative fourth-order continuation criterion

Wiener divergence forces pointwise fourth-order growth at least as fast as
the inverse remaining time. The last three theorems apply the actual
periodic energy inequality with its explicit constant. Regularization by
a positive constant allows the scalar argument to include zero initial energy.
-/

noncomputable section
open Set Filter
open scoped ENNReal Topology

namespace GsqgSingular.RateLower

variable {E : ℝ → ℝ} {C t s T ε : ℝ}

private theorem step (hC : 0 ≤ C) (hε : 0 < ε) (hts : t ≤ s)
    (hc : ContinuousOn E (Icc t s)) (hn : ∀ r ∈ Icc t s, 0 ≤ E r)
    (hd : ∀ r ∈ Ioo t s, ∃ d, HasDerivAt E d r ∧ d ≤ C * Real.sqrt (E r) * E r) :
    (Real.sqrt (E t + ε))⁻¹ ≤ (Real.sqrt (E s + ε))⁻¹ + C / 2 * (s - t) := by
  let g := fun r => (Real.sqrt (E r + ε))⁻¹
  have hp (r) (hr : r ∈ Icc t s) : 0 < E r + ε := add_pos_of_nonneg_of_pos (hn r hr) hε
  have hg : ContinuousOn g (Icc t s) :=
    (hc.add (continuousOn_const (c := ε))).sqrt.inv₀ fun r hr =>
      (Real.sqrt_pos_of_pos (hp r hr)).ne'
  have hdg (r) (hr : r ∈ interior (Icc t s)) :
      ∃ z, HasDerivAt g z r ∧ -(C / 2) ≤ z := by
    rw [interior_Icc] at hr
    obtain ⟨d, he, hb⟩ := hd r hr
    have hp' := hp r (Ioo_subset_Icc_self hr)
    have hq := Real.sqrt_pos_of_pos hp'
    refine ⟨_, ((he.add_const ε).sqrt hp'.ne').inv hq.ne', ?_⟩
    change -(C / 2) ≤ -(d / (2 * Real.sqrt (E r + ε))) / Real.sqrt (E r + ε) ^ 2
    rw [neg_div, neg_le_neg_iff, Real.sq_sqrt hp'.le]
    apply (div_le_iff₀ hp').mpr
    apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) hq)).mpr
    calc
      _ ≤ C * Real.sqrt (E r) * E r := hb
      _ ≤ C * Real.sqrt (E r + ε) * (E r + ε) :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (le_add_of_nonneg_right hε.le)) hC)
          (le_add_of_nonneg_right hε.le) (hn r (Ioo_subset_Icc_self hr))
          (mul_nonneg hC hq.le)
      _ = _ := by ring
  have hdiff : DifferentiableOn ℝ g (interior (Icc t s)) := by
    intro r hr
    obtain ⟨_, he, _⟩ := hdg r hr
    exact he.differentiableAt.differentiableWithinAt
  have hlo : ∀ r ∈ interior (Icc t s), -(C / 2) ≤ deriv g r := by
    intro r hr
    obtain ⟨_, he, hz⟩ := hdg r hr
    exact hz.trans_eq he.deriv.symm
  have h := (convex_Icc t s).mul_sub_le_image_sub_of_le_deriv hg hdiff hlo
    t (left_mem_Icc.mpr hts) s (right_mem_Icc.mpr hts) hts
  change g t ≤ g s + C / 2 * (s - t)
  linarith only [h]

/-- A one-sided differential inequality and arbitrarily large future values
give a bound at each earlier time, including the initial endpoint. -/
theorem scalar (hC : 0 ≤ C) (hE : ∀ b, 0 < b → b < T → ContinuousOn E (Icc 0 b))
    (hn : ∀ r ∈ Ico 0 T, 0 ≤ E r)
    (hd : ∀ r ∈ Ioo 0 T, ∃ d, HasDerivAt E d r ∧ d ≤ C * Real.sqrt (E r) * E r)
    (hlarge : ∀ r ∈ Ico 0 T, ∀ M : ℝ, ∃ b ∈ Ioo r T, M < Real.sqrt (E b))
    (ht : t ∈ Ico 0 T) : 1 ≤ C / 2 * (T - t) * Real.sqrt (E t) := by
  have hε (δ : ℝ) (hδ : 0 < δ) :
      1 ≤ C / 2 * (T - t) * Real.sqrt (E t + δ) := by
    have hp := Real.sqrt_pos_of_pos (add_pos_of_nonneg_of_pos (hn t ht) hδ)
    rw [← inv_le_iff_one_le_mul₀ hp]
    by_contra! h
    have hgap := sub_pos.mpr h
    obtain ⟨b, hb, hg⟩ := hlarge t ht ((Real.sqrt (E t + δ))⁻¹ - C / 2 * (T - t))⁻¹
    have hsmall := inv_lt_of_inv_lt₀ hgap
      (hg.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right hδ.le)))
    have hstep := step hC hδ hb.1.le
      ((hE b (ht.1.trans_lt hb.1) hb.2).mono (Icc_subset_Icc_left ht.1))
      (fun r hr => hn r ⟨ht.1.trans hr.1, hr.2.trans_lt hb.2⟩)
      (fun r hr => hd r ⟨ht.1.trans_lt hr.1, hr.2.trans hb.2⟩)
    have hbT := mul_le_mul_of_nonneg_left (sub_le_sub_left hb.2.le t)
      (div_nonneg hC (by norm_num : (0 : ℝ) ≤ 2))
    linarith only [hstep, hsmall, hbT]
  have hc : Continuous (fun δ => C / 2 * (T - t) * Real.sqrt (E t + δ)) :=
    continuous_const.mul (continuous_const.add continuous_id).sqrt
  have hl := (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  simpa only [add_zero] using ge_of_tendsto hl (eventually_mem_nhdsWithin.mono
    (fun δ hδ => hε δ hδ))

variable {α : ℝ} {θ : Path} {u : Velocity} {f : Field}

/-- The statement for the same path, retaining the energy constant and
without any presumed behavior of the classical solution at time T. -/
theorem explicit (hα : 1 < α) (hu : α ≤ 2) (hC : 0 ≤ C)
    (he : ∀ {S : ℝ}, Solves α f S θ u →
      ContinuousOn (fun r => hsEnergy 4 (fourier (θ r))) (Icc 0 S) ∧
      ∀ t ∈ Ioo 0 S, ∃ d : ℝ, HasDerivAt (fun r => hsEnergy 4 (fourier (θ r))) d t ∧
        d ≤ C * (wiener α (θ t)).toReal * hsEnergy 4 (fourier (θ t)))
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T)
    (hD : Diverges α θ T) (ht : t ∈ Ico 0 T) :
    1 ≤ C * Wiener.embedding / 2 * (T - t) * Real.sqrt (hsEnergy 4 (fourier (θ t))) := by
  have hpos := ht.1.trans_lt ht.2
  have hs (b : ℝ) (hb : 0 < b) (hbT : b < T) : Solves α f b θ u :=
    hm.solves b hb (((ENNReal.ofReal_lt_ofReal_iff hpos).mpr hbT).trans_eq hT.symm)
  have hr (b : ℝ) (hb : 0 < b) (hbT : b < T) : UniformDecay.Regular b θ := by
    have h := hs b hb hbT
    exact ⟨hb, h.smooth, h.periodic⟩
  have hn (r : ℝ) (_hr : r ∈ Ico 0 T) : 0 ≤ hsEnergy 4 (fourier (θ r)) :=
    tsum_nonneg fun k => mul_nonneg (by unfold hsWeight; positivity) (sq_nonneg _)
  refine scalar (mul_nonneg hC Wiener.embedding_pos.le) (fun b hb hbT =>
    (he (hs b hb hbT)).1) hn ?_ ?_ ht
  · intro r hr'
    obtain ⟨b, hrb, hbT⟩ := exists_between hr'.2
    have h := hs b (hr'.1.trans hrb) hbT
    obtain ⟨d, hd, hbound⟩ := (he h).2 r ⟨hr'.1, hrb⟩
    have hs' := Lifetime.slice h (show r ∈ Icc 0 b from ⟨hr'.1.le, hrb.le⟩)
    refine ⟨d, hd, hbound.trans (mul_le_mul_of_nonneg_right ?_ (hn r ⟨hr'.1.le, hr'.2⟩))⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Wiener.le_h4_of_smooth hα hu hs') hC
  · intro r hr' M
    obtain ⟨b, hb, hM⟩ := Wiener.arbitrarily_large hα hu hpos hr hD hr'.2
      (Wiener.embedding * M)
    rw [max_eq_right hr'.1] at hb
    have h := hs b (hr'.1.trans_lt hb.1) hb.2
    have hsb := Lifetime.slice h (right_mem_Icc.mpr h.positive.le)
    exact ⟨b, hb, lt_of_mul_lt_mul_left
      (hM.trans_le (Wiener.le_h4_of_smooth hα hu hsb)) Wiener.embedding_pos.le⟩

/-- The constant is fixed before the choice of the datum or the trajectory. -/
theorem h4_rate (hα : 1 < α) (hu : α ≤ 2)
    (ha : Lifetime.EnergyEstimate α (fun g => hsEnergy 4 (fourier g))) :
    ∃ K : ℝ, 0 < K ∧ ∀ {f : Field} {T : ℝ} {θ : Path} {u : Velocity},
      Maximal α f θ u → lifetime α f = ENNReal.ofReal T → Diverges α θ T →
      ∀ t ∈ Ico 0 T, 1 ≤ K * (T - t) * Real.sqrt (hsEnergy 4 (fourier (θ t))) := by
  obtain ⟨C, hC, he⟩ := ha
  have hk := div_nonneg (mul_nonneg hC Wiener.embedding_pos.le) (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨C * Wiener.embedding / 2 + 1, add_pos_of_nonneg_of_pos hk one_pos, ?_⟩
  intro f T θ u hm hT hD t ht
  exact (explicit hα hu hC (fun h => (he h).2) hm hT hD ht).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sub_pos.mpr ht.2).le)
      (Real.sqrt_nonneg _))

theorem h4_tendsto (hα : 1 < α) (hu : α ≤ 2)
    (ha : Lifetime.EnergyEstimate α (fun g => hsEnergy 4 (fourier g)))
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T)
    (hD : Diverges α θ T) :
    Tendsto (fun t => Real.sqrt (hsEnergy 4 (fourier (θ t)))) (𝓝[<] T) atTop := by
  obtain ⟨K, hK, h⟩ := h4_rate hα hu ha
  have hpos := ENNReal.ofReal_pos.mp (hm.positive.trans_eq hT)
  refine tendsto_atTop.2 fun b => ?_
  have hz : 0 < max b 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hδ := one_div_pos.mpr (mul_pos hK hz)
  filter_upwards [Ioo_mem_nhdsLT hpos, Ioo_mem_nhdsLT (sub_lt_self T hδ)] with t ht ht'
  have hsmall : T - t < 1 / (K * max b 1) := by linarith only [ht'.1]
  have hsmall' : K * (T - t) * max b 1 < 1 := by
    linarith only [(lt_div_iff₀ (mul_pos hK hz)).mp hsmall]
  have hl := h hm hT hD t ⟨ht.1.le, ht.2⟩
  exact (le_max_left _ _).trans
    (lt_of_mul_lt_mul_left (hsmall'.trans_le hl) (mul_pos hK (sub_pos.mpr ht.2)).le).le

/-- The inverse in this statement is in ℝ≥0∞. A zero initial norm forces
infinite lifetime, so the lower bound also covers the zero datum. -/
theorem lifespan_lower (hα : 1 < α) (hu : α ≤ 2)
    (ha : Lifetime.EnergyEstimate α (fun g => hsEnergy 4 (fourier g)))
    (hl : LocalTheory α) :
    ∃ K : ℝ, 0 < K ∧ ∀ g, SmoothPeriodic g →
      (ENNReal.ofReal (K * Real.sqrt (hsEnergy 4 (fourier g))))⁻¹ ≤ lifetime α g := by
  obtain ⟨K, hK, h⟩ := h4_rate hα hu ha
  refine ⟨K, hK, ?_⟩
  intro g hg
  obtain ⟨θ, u, hm, hd⟩ := hl g hg
  by_cases hinf : lifetime α g = ⊤
  · rw [hinf]
    exact le_top
  let R := (lifetime α g).toReal
  have hp : 0 < R := ENNReal.toReal_pos hm.positive.ne' hinf
  have he : lifetime α g = ENNReal.ofReal R := (ENNReal.ofReal_toReal hinf).symm
  obtain ⟨s, hs, hsR⟩ := exists_between hp
  have hi :=
    (hm.solves s hs (((ENNReal.ofReal_lt_ofReal_iff hp).mpr hsR).trans_eq he.symm)).initial
  have hk := h hm he (hd R he) 0 ⟨le_rfl, hp⟩
  rw [hi, sub_zero, mul_comm K R, mul_assoc] at hk
  have hn : 0 < K * Real.sqrt (hsEnergy 4 (fourier g)) :=
    pos_of_mul_pos_right (zero_lt_one.trans_le hk) hp.le
  rw [he, ← one_div, ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos hn]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hn).mpr hk)

private theorem power_comparison {p : ℝ} (hts : t ≤ s) (hsT : s < T)
    (hc : ContinuousOn E (Icc t s))
    (hd : ∀ r ∈ Ioo t s, ∃ d, HasDerivAt E d r ∧ (T - r) * d ≤ p * E r) :
    (T - s) ^ p * E s ≤ (T - t) ^ p * E t := by
  let F := fun r => (T - r) ^ p * E r
  have hpos (r : ℝ) (hr : r ∈ Icc t s) : 0 < T - r := sub_pos.mpr (hr.2.trans_lt hsT)
  have hcont : ContinuousOn F (Icc t s) :=
    ((continuousOn_const.sub continuousOn_id).rpow_const fun r hr =>
      Or.inl (hpos r hr).ne').mul hc
  have hder (r : ℝ) (hr : r ∈ interior (Icc t s)) :
      ∃ z, HasDerivAt F z r ∧ z ≤ 0 := by
    rw [interior_Icc] at hr
    obtain ⟨d, hder, hle⟩ := hd r hr
    have hp := hpos r (Ioo_subset_Icc_self hr)
    have ha : HasDerivAt (fun r => T - r) (-1) r := by
      simpa only [Pi.sub_apply, zero_sub] using! (hasDerivAt_const r T).sub (hasDerivAt_id' r)
    refine ⟨_, (ha.rpow_const (p := p) (Or.inl hp.ne')).mul hder, ?_⟩
    change -1 * p * (T - r) ^ (p - 1) * E r + (T - r) ^ p * d ≤ 0
    have he : (T - r) ^ p = (T - r) ^ (p - 1) * (T - r) := by
      rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hp.le (p - 1))]
  have ha : AntitoneOn F (Icc t s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) hcont
    · intro r hr
      obtain ⟨_, h, _⟩ := hder r hr
      exact h.differentiableAt.differentiableWithinAt
    · intro r hr
      obtain ⟨_, h, hz⟩ := hder r hr
      exact h.deriv.trans_le hz
  exact ha (left_mem_Icc.mpr hts) (right_mem_Icc.mpr hts) hts

/-- For every exponent below 2 the dimensionless coefficient exceeds
that exponent at some later time. This is a limsup statement. -/
theorem peak_scalar {A : ℝ → ℝ} {K p : ℝ}
    (hE : ∀ b, 0 < b → b < T → ContinuousOn E (Icc 0 b))
    (hn : ∀ r ∈ Ico 0 T, 0 ≤ E r)
    (hd : ∀ r ∈ Ioo 0 T, ∃ d, HasDerivAt E d r ∧ d ≤ A r * E r)
    (hl : ∀ r ∈ Ico 0 T, 1 ≤ K * (T - r) * Real.sqrt (E r))
    (hp : p < 2) (hs : s ∈ Ico 0 T) :
    ∃ r ∈ Ioo s T, p < (T - r) * A r := by
  by_contra! hsmall
  have hhi (b : ℝ) (hb : b ∈ Ioo s T) : (T - b) ^ p * E b ≤ (T - s) ^ p * E s := by
    refine power_comparison hb.1.le hb.2 ((hE b (hs.1.trans_lt hb.1) hb.2).mono
      (Icc_subset_Icc_left hs.1)) ?_
    intro r hr
    have hrT := hr.2.trans hb.2
    obtain ⟨d, hd', hdle⟩ := hd r ⟨hs.1.trans_lt hr.1, hrT⟩
    refine ⟨d, hd', (mul_le_mul_of_nonneg_left hdle (sub_pos.mpr hrT).le).trans ?_⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hsmall r ⟨hr.1, hrT⟩)
      (hn r ⟨hs.1.trans hr.1.le, hrT⟩)
  let H := fun r => K ^ 2 * (T - r) ^ (2 - p) * ((T - s) ^ p * E s)
  have hcont : Continuous H :=
    (continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
      (fun _ => Or.inr (sub_pos.mpr hp).le))).mul continuous_const
  have hbound : 1 ≤ H T := by
    apply ge_of_tendsto (hcont.continuousWithinAt (x := T) (s := Iio T)).tendsto
    filter_upwards [Ioo_mem_nhdsLT hs.2] with b hb
    have ht : b ∈ Ico 0 T := ⟨hs.1.trans hb.1.le, hb.2⟩
    have hpos := sub_pos.mpr hb.2
    have hsq := one_le_pow₀ (hl b ht) (n := 2)
    rw [mul_pow, mul_pow, Real.sq_sqrt (hn b ht)] at hsq
    calc
      _ ≤ K ^ 2 * (T - b) ^ 2 * E b := hsq
      _ = K ^ 2 * (T - b) ^ (2 - p) * ((T - b) ^ p * E b) := by
        rw [mul_assoc (K ^ 2) ((T - b) ^ (2 - p)), ← mul_assoc ((T - b) ^ (2 - p)),
          ← Real.rpow_add hpos, sub_add_cancel, Real.rpow_two, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hhi b hb)
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hpos.le _))
  norm_num [H, Real.zero_rpow (sub_pos.mpr hp).ne'] at hbound

/-- Quantitative bound for the actual periodic equation. It applies to
every singular maximal trajectory, without an additional energy hypothesis. -/
theorem pointwise (hα : 1 < α) (hu : α ≤ 2) (hm : Maximal α f θ u)
    (hT : lifetime α f = ENNReal.ofReal T) (hD : Diverges α θ T)
    (ht : t ∈ Ico 0 T) :
    1 ≤ 128 * Wiener.embedding * (T - t) * Real.sqrt (hsEnergy 4 (fourier (θ t))) := by
  rw [show 128 * Wiener.embedding = 4 ^ 4 * Wiener.embedding / 2 by ring]
  refine explicit hα hu (by positivity) ?_ hm hT hD ht
  intro S h
  refine ⟨h.hs_continuous 4, ?_⟩
  intro r hr
  have hr' := Ioo_subset_Icc_self hr
  exact ⟨_, (h.hs_derivative 4 hr').hasDerivAt (Icc_mem_nhds hr.1 hr.2),
    (le_abs_self _).trans (h.hs_rate hα hu 4 hr')⟩

/-- The energy constant is 4^4. A uniform bound by p/(T−t) on any final
interval is impossible for p < 2/4^4. This does not require a monotone
Wiener seminorm. -/
theorem wiener_peak (hα : 1 < α) (hu : α ≤ 2) (hm : Maximal α f θ u)
    (hT : lifetime α f = ENNReal.ofReal T) (hD : Diverges α θ T)
    {p : ℝ} (hp : p < 1 / 128) (hs : s ∈ Ico 0 T) :
    ∃ r ∈ Ioo s T, p < (T - r) * (wiener α (θ r)).toReal := by
  have hpos := hs.1.trans_lt hs.2
  have hsol (b : ℝ) (hb : 0 < b) (hbT : b < T) : Solves α f b θ u :=
    hm.solves b hb (((ENNReal.ofReal_lt_ofReal_iff hpos).mpr hbT).trans_eq hT.symm)
  have hn (r : ℝ) (_hr : r ∈ Ico 0 T) : 0 ≤ hsEnergy 4 (fourier (θ r)) :=
    tsum_nonneg fun k => mul_nonneg (by unfold hsWeight; positivity) (sq_nonneg _)
  have hd (r : ℝ) (hr : r ∈ Ioo 0 T) :
      ∃ d, HasDerivAt (fun t => hsEnergy 4 (fourier (θ t))) d r ∧
        d ≤ (4 ^ 4 * (wiener α (θ r)).toReal) * hsEnergy 4 (fourier (θ r)) := by
    obtain ⟨b, hrb, hbT⟩ := exists_between hr.2
    have h := hsol b (hr.1.trans hrb) hbT
    have hr' : r ∈ Icc 0 b := ⟨hr.1.le, hrb.le⟩
    exact ⟨_, (h.hs_derivative 4 hr').hasDerivAt (Icc_mem_nhds hr.1 hrb),
      (le_abs_self _).trans (h.hs_rate hα hu 4 hr')⟩
  obtain ⟨r, hr, h⟩ := peak_scalar (A := fun r => 4 ^ 4 * (wiener α (θ r)).toReal)
    (fun b hb hbT => (hsol b hb hbT).hs_continuous 4) hn hd
    (fun _ ht => pointwise hα hu hm hT hD ht) (show 256 * p < 2 by linarith) hs
  exact ⟨r, hr, by linarith only [h]⟩

/-- The two rates concern one trajectory of the same smooth datum. The
existence of a finite-lifespan datum is not asserted here. -/
theorem blowup_rates (hα : 1 < α) (hu : α ≤ 2) (hb : BlowupAt α T f) :
    ∃ θ u, Maximal α f θ u ∧ Diverges α θ T ∧
      (∀ t ∈ Ico 0 T,
        1 ≤ 128 * Wiener.embedding * (T - t) * Real.sqrt (hsEnergy 4 (fourier (θ t)))) ∧
      Tendsto (fun t => Real.sqrt (hsEnergy 4 (fourier (θ t)))) (𝓝[<] T) atTop ∧
      ∀ p < (1 / 128 : ℝ), ∀ s ∈ Ico 0 T, ∃ r ∈ Ioo s T,
        p < (T - r) * (wiener α (θ r)).toReal := by
  obtain ⟨_, _, he, θ, u, hm, hd⟩ := hb
  exact ⟨θ, u, hm, hd, fun _ ht => pointwise hα hu hm he hd ht,
    h4_tendsto hα hu (energyEstimate hα hu 4) hm he hd,
    fun _ hp _ hs => wiener_peak hα hu hm he hd hp hs⟩

end GsqgSingular.RateLower
