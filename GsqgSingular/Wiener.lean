/- Jianuo Xu, 2026. CC BY 4.0.
   Continuation arguments adapted from Jianuo Xu, x-jn/gsqg-blowup,
   Gsqg/Lifetime.lean and Gsqg/Gradient.lean at 5315524442723829cee65b04dccfa85617ac1f0a.
   The control functional here includes the order of the velocity gradient. -/
module

public import GsqgSingular.UniformDecay
public import GsqgSingular.TriadDefs
public import GsqgSingular.Lifetime
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

/-!
# The angular Fourier continuation functional

On a regular closed slab the defining series has a summable majorant independent
of time. This identifies both the ordinary and the extended integrals and rules
out divergence on a smooth closed solution. The last section gives the exact
local hypotheses that suffice for the maximal-solution conclusion.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace GsqgSingular

variable {α S : ℝ} {θ : Path} {u : Velocity} {f : Field}

namespace Wiener

theorem power_nonneg (α : ℝ) (k : Mode) : 0 ≤ freq k ^ α :=
  Real.rpow_nonneg (Real.sqrt_nonneg _) _

theorem power_eq (α : ℝ) (k : Mode) :
    freq k ^ α = ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ (α / 2) := by
  rw [freq, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

theorem power_le (hα : 1 < α) (hu : α ≤ 2) (k : Mode) :
    freq k ^ α ≤ Decay.weight k ^ 2 := by
  rw [power_eq]
  have hs : (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 ≤ Decay.weight k ^ 2 := by
    have h := Decay.sobolevWeight_le 1 k
    simp only [Decay.sobolevWeight, pow_one, mul_one] at h
    linarith
  calc
    _ ≤ (Decay.weight k ^ 2) ^ (α / 2) :=
      Real.rpow_le_rpow (by positivity) hs (by linarith)
    _ ≤ (Decay.weight k ^ 2) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (Decay.one_le_weight k)) (by linarith)
    _ = _ := Real.rpow_one _

theorem summable (hα : 1 < α) (hu : α ≤ 2) (hf : SmoothPeriodic f) :
    Summable (fun k => freq k ^ α * ‖fourier f k‖) :=
  (Decay.summable_fourier hf 2).of_nonneg_of_le
    (fun k => mul_nonneg (power_nonneg α k) (norm_nonneg _))
    (fun k => mul_le_mul_of_nonneg_right (power_le hα hu k) (norm_nonneg _))

theorem eq_ofReal_tsum (hα : 1 < α) (hu : α ≤ 2) (hf : SmoothPeriodic f) :
    wiener α f = ENNReal.ofReal (∑' k, freq k ^ α * ‖fourier f k‖) := by
  rw [wiener, ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (power_nonneg α k) (norm_nonneg _)) (summable hα hu hf)]
  apply tsum_congr
  intro k
  by_cases hk : k = 0
  · have ha := (zero_lt_one.trans hα).ne'
    simp [hk, freq, Real.zero_rpow ha]
  rw [ite_eq_right hk, power_eq]

theorem finite (hα : 1 < α) (hu : α ≤ 2) (hf : SmoothPeriodic f) :
    wiener α f ≠ ⊤ := by
  rw [eq_ofReal_tsum hα hu hf]
  exact ENNReal.ofReal_ne_top

theorem tsum_eq (hα : 1 < α) (hu : α ≤ 2) (hf : SmoothPeriodic f) :
    (∑' k, freq k ^ α * ‖fourier f k‖) = (wiener α f).toReal := by
  rw [eq_ofReal_tsum hα hu hf, ENNReal.toReal_ofReal
    (tsum_nonneg fun k => mul_nonneg (power_nonneg α k) (norm_nonneg _))]

theorem hasSum (hα : 1 < α) (hu : α ≤ 2) (hf : SmoothPeriodic f) :
    HasSum (fun k => freq k ^ α * ‖fourier f k‖) (wiener α f).toReal :=
  (tsum_eq hα hu hf) ▸ (summable hα hu hf).hasSum

theorem continuousOn (hα : 1 < α) (hu : α ≤ 2) (h : UniformDecay.Regular S θ) :
    ContinuousOn (fun t => (wiener α (θ t)).toReal) (Icc 0 S) := by
  obtain ⟨B, hB, hm⟩ := h.bound 2
  refine (continuousOn_tsum (s := Icc 0 S)
    (f := fun k t => freq k ^ α * ‖fourier (θ t) k‖)
    (fun k => continuousOn_const.mul (h.coeff_smooth k).continuousOn.norm) hB ?_).congr
    (fun _ ht => (tsum_eq hα hu (h.slice ht)).symm)
  intro k t ht
  rw [Real.norm_of_nonneg (mul_nonneg (power_nonneg _ _) (norm_nonneg _))]
  exact (mul_le_mul_of_nonneg_right (power_le hα hu k) (norm_nonneg _)).trans (hm k t ht)

theorem bounded (hα : 1 < α) (hu : α ≤ 2) (h : UniformDecay.Regular S θ) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 S, (wiener α (θ t)).toReal ≤ C := by
  obtain ⟨x, _, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.positive.le)
    (continuousOn hα hu h)
  exact ⟨(wiener α (θ x)).toReal, fun _ ht => hm ht⟩

theorem continuousOn_ennreal (hα : 1 < α) (hu : α ≤ 2) (h : UniformDecay.Regular S θ) :
    ContinuousOn (fun t => wiener α (θ t)) (Icc 0 S) :=
  (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn hα hu h)).congr
    (fun _ ht => (ENNReal.ofReal_toReal (finite hα hu (h.slice ht))).symm)

theorem lintegral_ne_top (hα : 1 < α) (hu : α ≤ 2) (h : UniformDecay.Regular S θ) :
    (∫⁻ t in Ico 0 S, wiener α (θ t)) ≠ ⊤ := by
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.positive.le)
    (continuousOn_ennreal hα hu h)
  refine ne_of_lt ((setLIntegral_mono' measurableSet_Ico
    (g := fun _ => wiener α (θ x)) (fun _ ht => hm (Ico_subset_Icc_self ht))).trans_lt ?_)
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top (finite hα hu (h.slice hx)).lt_top measure_Ico_lt_top

theorem integral_eq (hα : 1 < α) (hu : α ≤ 2) (h : UniformDecay.Regular S θ) :
    (∫ t in (0 : ℝ)..S, (wiener α (θ t)).toReal) =
      (∫⁻ t in Ico 0 S, wiener α (θ t)).toReal := by
  rw [intervalIntegral.integral_of_le h.positive.le, ← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ico]
  apply integral_toReal
  · exact ((continuousOn_ennreal hα hu h).mono Ico_subset_Icc_self).aemeasurable measurableSet_Ico
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    exact (finite hα hu (h.slice (Ico_subset_Icc_self ht))).lt_top

/-- Uniform in the exponent. The extra unit makes positivity immediate. -/
def embedding : ℝ := 1 + Real.sqrt (∑' k : Mode, (3 / Decay.weight k ^ 2) ^ 2)

theorem embedding_pos : 0 < embedding := add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)

theorem hsWeight_eq (m : ℕ) (k : Mode) : hsWeight m k = Decay.sobolevWeight m k := by
  rw [hsWeight, freq, Real.sq_sqrt (by positivity), Decay.sobolevWeight, add_assoc]

theorem summable_hs (hf : SmoothPeriodic f) (m : ℕ) :
    Summable (fun k => hsWeight m k * ‖fourier f k‖ ^ 2) := by
  simp only [hsWeight_eq]
  exact Decay.summable_sobolev hf m

theorem weight_sq_le (k : Mode) : Decay.weight k ^ 2 ≤ 3 * (1 + freq k ^ 2) := by
  rw [freq, Real.sq_sqrt (by positivity), Decay.weight, ← sq_abs (k.1 : ℝ), ← sq_abs (k.2 : ℝ)]
  nlinarith only [sq_nonneg (1 - |(k.1 : ℝ)|), sq_nonneg (1 - |(k.2 : ℝ)|),
    sq_nonneg (|(k.1 : ℝ)| - |(k.2 : ℝ)|)]

theorem power_le_hsWeight (hα : 1 < α) (hu : α ≤ 2) (k : Mode) :
    freq k ^ α ≤ 1 + freq k ^ 2 := by
  rw [power_eq, freq, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (1 + ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) ^ (α / 2) :=
      Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left zero_le_one) (by linarith)
    _ ≤ (1 + ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity)) (by linarith)
    _ = _ := Real.rpow_one _

private theorem factor_le (hα : 1 < α) (hu : α ≤ 2) (k : Mode) :
    freq k ^ α ≤ 3 / Decay.weight k ^ 2 * (1 + freq k ^ 2) ^ 2 := by
  refine (power_le_hsWeight hα hu k).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos (Decay.weight_pos k) _)]
  calc
    _ ≤ (1 + freq k ^ 2) * (3 * (1 + freq k ^ 2)) :=
      mul_le_mul_of_nonneg_left (weight_sq_le k) (by positivity)
    _ = _ := by ring

theorem summable_factor : Summable (fun k : Mode => (3 / Decay.weight k ^ 2) ^ 2) := by
  convert Decay.summable_plane.mul_left 9 using 1
  ext k
  rw [div_pow, ← pow_mul]
  norm_num [div_eq_mul_inv]

variable {a : Mode → ℂ}

/-- A bound for every finite set of frequencies, independently of its shape
or the choice of a Galerkin cut-off. No reality symmetry is required. -/
theorem sum_le_h4 (hα : 1 < α) (hu : α ≤ 2)
    (ha : Summable (fun k => hsWeight 4 k * ‖a k‖ ^ 2)) (s : Finset Mode) :
    ∑ k ∈ s, freq k ^ α * ‖a k‖ ≤ embedding * Real.sqrt (hsEnergy 4 a) := by
  let b (k : Mode) := 3 / Decay.weight k ^ 2
  let d (k : Mode) := (1 + freq k ^ 2) ^ 2 * ‖a k‖
  have hds (k : Mode) : d k ^ 2 = hsWeight 4 k * ‖a k‖ ^ 2 := by
    dsimp only [d]
    rw [mul_pow, ← pow_mul]
    rfl
  have hb : Real.sqrt (∑ k ∈ s, b k ^ 2) ≤ embedding := by
    refine (Real.sqrt_le_sqrt ?_).trans (le_add_of_nonneg_left zero_le_one)
    exact summable_factor.sum_le_tsum s (fun _ _ => sq_nonneg _)
  have hd : Real.sqrt (∑ k ∈ s, d k ^ 2) ≤ Real.sqrt (hsEnergy 4 a) := by
    simp_rw [hds]
    exact Real.sqrt_le_sqrt (ha.sum_le_tsum s (by
      intro k _
      rw [← hds]
      exact sq_nonneg _))
  calc
    _ ≤ ∑ k ∈ s, b k * d k := by
      refine Finset.sum_le_sum fun k _ => ?_
      dsimp only [d]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (factor_le hα hu k) (norm_nonneg _)
    _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt s b d).trans
      (mul_le_mul hb hd (Real.sqrt_nonneg _) embedding_pos.le)

theorem summable_of_h4 (hα : 1 < α) (hu : α ≤ 2)
    (ha : Summable (fun k => hsWeight 4 k * ‖a k‖ ^ 2)) :
    Summable (fun k => freq k ^ α * ‖a k‖) :=
  summable_of_sum_le (fun k => mul_nonneg (power_nonneg α k) (norm_nonneg _))
    (sum_le_h4 hα hu ha)

theorem le_h4 (hα : 1 < α) (hu : α ≤ 2)
    (ha : Summable (fun k => hsWeight 4 k * ‖a k‖ ^ 2)) :
    (∑' k, freq k ^ α * ‖a k‖) ≤ embedding * Real.sqrt (hsEnergy 4 a) :=
  (summable_of_h4 hα hu ha).tsum_le_of_sum_le (sum_le_h4 hα hu ha)

theorem le_h4_of_smooth (hα : 1 < α) (hu : α ≤ 2) (hf : SmoothPeriodic f) :
    (wiener α f).toReal ≤ embedding * Real.sqrt (hsEnergy 4 (fourier f)) := by
  rw [← tsum_eq hα hu hf]
  exact le_h4 hα hu (summable_hs hf 4)

variable {T : ℝ}

/-- Failure of smooth continuation in the class of all periodic paths.
A putative extension need not satisfy an equation at the last time. -/
theorem no_regular_extension (hα : 1 < α) (hu : α ≤ 2) (hd : Diverges α θ T) :
    ¬∃ ψ, UniformDecay.Regular T ψ ∧ EqOn ψ θ (Ico 0 T) := by
  rintro ⟨ψ, hr, he⟩
  apply lintegral_ne_top hα hu hr
  refine Eq.trans ?_ hd
  apply setLIntegral_congr_fun measurableSet_Ico
  intro t ht
  exact congrArg (wiener α) (he ht)

/-- Genuine H⁴ energy is summable at each time by the regularity of the
slice. Thus neither the sum nor its integral uses a divergent real sum. -/
theorem h4_divergence (hα : 1 < α) (hu : α ≤ 2)
    (hf : ∀ t ∈ Ico 0 T, SmoothPeriodic (θ t)) (hd : Diverges α θ T) :
    (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.sqrt (hsEnergy 4 (fourier (θ t))))) = ⊤ := by
  have hle : (∫⁻ t in Ico 0 T, wiener α (θ t)) ≤
      ∫⁻ t in Ico 0 T, ENNReal.ofReal embedding *
        ENNReal.ofReal (Real.sqrt (hsEnergy 4 (fourier (θ t)))) := by
    refine setLIntegral_mono' measurableSet_Ico fun t ht => ?_
    rw [← ENNReal.ofReal_mul embedding_pos.le, ← ENNReal.ofReal_toReal (finite hα hu (hf t ht))]
    exact ENNReal.ofReal_le_ofReal (le_h4_of_smooth hα hu (hf t ht))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hle
  by_contra h
  exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h) (top_unique (hd.symm.trans_le hle))

theorem arbitrarily_large (hα : 1 < α) (hu : α ≤ 2) (hT : 0 < T)
    (hr : ∀ b : ℝ, 0 < b → b < T → UniformDecay.Regular b θ)
    (hd : Diverges α θ T) {s : ℝ} (hs : s < T) (M : ℝ) :
    ∃ t ∈ Ioo (max 0 s) T, M < (wiener α (θ t)).toReal := by
  obtain ⟨b, hb, hbT⟩ := exists_between (max_lt hT hs)
  obtain ⟨C, hc⟩ := bounded hα hu (hr b (max_lt_iff.mp hb).1 hbT)
  by_contra! h
  apply ne_of_lt (a := ∫⁻ t in Ico 0 T, wiener α (θ t)) (b := ⊤) _ hd
  refine (setLIntegral_mono' measurableSet_Ico
    (g := fun _ => ENNReal.ofReal (max C M)) ?_).trans_lt ?_
  · intro t ht
    obtain ⟨r, htr, hrT⟩ := exists_between ht.2
    have ht' := (hr r (ht.1.trans_lt htr) hrT).slice (show t ∈ Icc 0 r from ⟨ht.1,htr.le⟩)
    rw [← ENNReal.ofReal_toReal (finite hα hu ht')]
    apply ENNReal.ofReal_le_ofReal
    rcases le_or_gt t b with htb | htb
    · exact (hc t ⟨ht.1, htb⟩).trans (le_max_left _ _)
    · exact (h t ⟨hb.trans htb, ht.2⟩).trans (le_max_right _ _)
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ico_lt_top

/-- Concrete consequences for the very same maximal trajectory as in
the finite-lifespan assertion. This is conditional on that assertion. -/
theorem consequences (hα : 1 < α) (hu : α ≤ 2) (hb : BlowupAt α T f) :
    ∃ θ u, Maximal α f θ u ∧ Diverges α θ T ∧
      (¬∃ ψ, UniformDecay.Regular T ψ ∧ EqOn ψ θ (Ico 0 T)) ∧
      (∀ t ∈ Ico 0 T, Summable (fun k => hsWeight 4 k * ‖fourier (θ t) k‖ ^ 2)) ∧
      (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.sqrt (hsEnergy 4 (fourier (θ t))))) = ⊤ ∧
      ∀ s < T, ∀ M : ℝ, ∃ t ∈ Ioo (max 0 s) T,
        M < Real.sqrt (hsEnergy 4 (fourier (θ t))) := by
  obtain ⟨_, hT, he, θ, u, hm, hd⟩ := hb
  have hr (b : ℝ) (h : 0 < b) (hlt : b < T) : UniformDecay.Regular b θ := by
    have hs := hm.solves b h (((ENNReal.ofReal_lt_ofReal_iff hT).mpr hlt).trans_eq he.symm)
    exact ⟨h, hs.smooth, hs.periodic⟩
  have hf (t : ℝ) (ht : t ∈ Ico 0 T) : SmoothPeriodic (θ t) := by
    obtain ⟨b, htb, hbT⟩ := exists_between ht.2
    exact (hr b (ht.1.trans_lt htb) hbT).slice ⟨ht.1, htb.le⟩
  refine ⟨θ, u, hm, hd, no_regular_extension hα hu hd,
    fun t ht => summable_hs (hf t ht) 4, h4_divergence hα hu hf hd, ?_⟩
  intro s hs M
  obtain ⟨t, ht, hm⟩ := arbitrarily_large hα hu hT hr hd hs (embedding * M)
  have ht' : t ∈ Ico 0 T := ⟨(le_max_left _ _).trans ht.1.le, ht.2⟩
  exact ⟨t, ht, lt_of_mul_lt_mul_left
    (hm.trans_le (le_h4_of_smooth hα hu (hf t ht'))) embedding_pos.le⟩

end Wiener

namespace Lifetime

variable {A : Field → ℝ}

/-- The Gronwall coefficient is the Wiener seminorm of order α. The
nonnegative energy may be chosen independently of that seminorm. -/
def EnergyEstimate (α : ℝ) (A : Field → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Field} {S : ℝ} {θ : Path} {u : Velocity}, Solves α f S θ u →
    0 ≤ A f ∧ ContinuousOn (fun t => A (θ t)) (Icc 0 S) ∧
    ∀ t ∈ Ioo 0 S, ∃ d : ℝ, HasDerivAt (fun s => A (θ s)) d t ∧
      d ≤ C * (wiener α (θ t)).toReal * A (θ t)

theorem integral_control (hα : 1 < α) (hu : α ≤ 2) (ha : EnergyEstimate α A) :
    IntegralControl α A := by
  obtain ⟨C, hc, ha⟩ := ha
  intro f B hb
  refine ⟨A f * Real.exp (C * B.toReal), ?_⟩
  intro S θ u h hB
  obtain ⟨hp, hE, hd⟩ := ha h
  have hr : UniformDecay.Regular S θ := ⟨h.positive, h.smooth, h.periodic⟩
  have hg := Wiener.continuousOn hα hu hr
  have hk := gronwall h.positive.le hE ((continuousOn_const (c := C)).mul hg) hd
  simp only [Pi.mul_apply] at hk
  rw [intervalIntegral.integral_const_mul, Wiener.integral_eq hα hu hr, h.initial] at hk
  have hi := (ENNReal.toReal_le_toReal (Wiener.lintegral_ne_top hα hu hr) hb).mpr hB
  exact hk.trans (mul_le_mul_of_nonneg_left
    (Real.exp_monotone (mul_le_mul_of_nonneg_left hi hc)) hp)

/-- Closed solutions restart strictly before the endpoint, so no matching
of a solution's one-sided derivatives at a single joining time is needed. -/
theorem extend_closed (hα : 1 < α) (hu : α ≤ 2) (hUnique : UniqueClosed α)
    (h0 : UniformDuration α A) (hc : IntegralControl α A) (h : ExistsThrough α f S) :
    ∃ T : ℝ, S < T ∧ ExistsThrough α f T := by
  obtain ⟨θ, u, hs⟩ := h
  have hr : UniformDecay.Regular S θ := ⟨hs.positive, hs.smooth, hs.periodic⟩
  exact continue_beyond hUnique h0 hc hs.positive (fun _ ht htS => restrict hs ht htS.le)
    (Wiener.lintegral_ne_top hα hu hr)

theorem local_theory (hα : 1 < α) (hu : α ≤ 2) (hUnique : UniqueClosed α)
    (h0 : UniformDuration α A) (hc : IntegralControl α A) : LocalTheory α := by
  intro f hf
  obtain ⟨θ, u, h⟩ := maximal_of_extension hUnique (initial_existence h0 hf)
    (fun _ h => extend_closed hα hu hUnique h0 hc h)
  exact ⟨θ, u, h, fun _ he => maximal_divergence hUnique h0 hc h he⟩

theorem local_theory_of_energy (hα : 1 < α) (hu : α ≤ 2) (hUnique : UniqueClosed α)
    (h0 : UniformDuration α A) (ha : EnergyEstimate α A) : LocalTheory α :=
  local_theory hα hu hUnique h0 (integral_control hα hu ha)

end Lifetime

end GsqgSingular
