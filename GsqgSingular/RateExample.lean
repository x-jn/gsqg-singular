/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.Local
public import GsqgSingular.Nonuniform
public import GsqgSingular.RateSpectrum

@[expose] public section

/-!
# The fixed-order tame inequality cannot gain a vanishing endpoint factor

Actual solutions from real trigonometric polynomials have a uniformly
positive initial energy derivative and bounded control and energy. The
same obstruction holds for estimates asserted only at positive times.
No conclusion about the maximal lifetime follows from these examples.
-/

noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace GsqgSingular.RateExample
open Galerkin

variable {α S : ℝ} {m : ℕ} {p q r : Mode} {f : Field} {θ : Path} {u : Velocity}

def high (m : ℕ) (q : Mode) : ℝ := (Real.sqrt (hsWeight m q))⁻¹

def cap (m : ℕ) : ℝ := 2 * (2^m + 1 + 4^m)

theorem cap_pos (m : ℕ) : 0 < cap m := by unfold cap; positivity

theorem high_pos (m : ℕ) (q : Mode) : 0 < high m q := by
  unfold high hsWeight; positivity

theorem high_normalized (m : ℕ) (q : Mode) : high m q ^ 2 * hsWeight m q = 1 := by
  rw [high, inv_pow, Real.sq_sqrt (Triad.weight_nonneg _ _)]
  exact inv_mul_cancel₀ (by unfold hsWeight; positivity)

theorem high_small (hm : 2 ≤ m) (q : Mode) : high m q * freq q ^ 2 ≤ 1 := by
  have hx : 0 < hsWeight m q := by unfold hsWeight; positivity
  rw [high, inv_mul_le_iff₀ (Real.sqrt_pos_of_pos hx), mul_one]
  apply (Real.le_sqrt (sq_nonneg _) hx.le).mpr
  exact (pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) 2).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (sq_nonneg _)) hm)

private theorem high_freq_bound (h : p+q+r=0) (hpq : freq p ≤ freq q) :
    freq r ^ 2 ≤ 4 * freq q ^ 2 := by
  have hh : freq r ≤ 2 * freq q := by
    rw [eq_neg_of_add_eq_zero_right h, freq_neg]
    linarith only [hpq, freq_add_le p q]
  exact (pow_le_pow_left₀ (freq_nonneg _) hh 2).trans_eq (by ring)

private theorem high_wt_bound (m : ℕ) (h : p+q+r=0) (hpq : freq p ≤ freq q) :
    hsWeight m r ≤ 4^m * hsWeight m q := by
  rw [hsWeight, hsWeight, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [high_freq_bound h hpq]) _

private theorem nonzero (hk : 1 ≤ freq p) : p ≠ 0 := by
  intro e
  rw [e, freq_zero] at hk
  exact (not_le_of_gt zero_lt_one) hk

theorem control_bound (hu : α ≤ 2) (hm : 2 ≤ m)
    (h : p+q+r=0) (hp : freq p = 1) (hpq : freq p ≤ freq q) (hqr : freq q ≤ freq r) :
    control α (coefficients p q r (high m q)) ≤ 12 := by
  have hq := hp.ge.trans hpq
  have hr := hq.trans hqr
  have hq' : freq q ^ α ≤ freq q ^ 2 := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hq hu
  have hr' : freq r ^ α ≤ freq r ^ 2 := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hr hu
  have hsum := add_le_add hq' (hr'.trans (high_freq_bound h hpq))
  rw [control_eq _ (nonzero hp.ge) (nonzero hq) (nonzero hr) (high_pos _ _).le,
    hp, Real.one_rpow]
  linarith only [high_small hm q, mul_le_mul_of_nonneg_left hsum (high_pos m q).le]

theorem energy_bound (m : ℕ) (h : p+q+r=0) (hp : freq p = 1)
    (hpq : freq p ≤ freq q) (hqr : freq q ≤ freq r) (hw : wedge p q ≠ 0) :
    hsEnergy m (coefficients p q r (high m q)) ≤ cap m := by
  have hq := hp.ge.trans hpq
  have hr := hq.trans hqr
  have hpw : hsWeight m p = 2^m := by rw [hsWeight, hp, one_pow, one_add_one_eq_two]
  rw [energy_eq _ (nonzero hp.ge) (nonzero hq) (nonzero hr) (high_pos _ _).le h hw,
    hpw, cap]
  have hh := mul_le_mul_of_nonneg_left (high_wt_bound m h hpq) (sq_nonneg (high m q))
  rw [mul_left_comm, high_normalized] at hh
  rw [mul_add (high m q ^ 2), high_normalized]
  linarith only [hh]

/-- Real, periodic initial datum with the prescribed six coefficients. -/
def initial (m : ℕ) (p q r : Mode) := Synthesis.realSeries (coefficients p q r (high m q))

theorem initial_coeff (m : ℕ) (p q r : Mode) :
    fourier (initial m p q r) = coefficients p q r (high m q) :=
  funext (Synthesis.coefficient (symmetric _ _ _ _) (moments _ _ _ _).summable)

theorem datum (m : ℕ) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    Datum (initial m p q r) := by
  refine ⟨⟨Synthesis.realSeries_smooth (moments _ _ _ _), Synthesis.realSeries_periodic _⟩, ?_⟩
  apply Complex.ofReal_injective
  rw [← FourierUnique.fourier_zero, initial_coeff]
  simp [coefficients, amplitude, spike, hp.symm, hq.symm, hr.symm,
    (neg_ne_zero.mpr hp).symm, (neg_ne_zero.mpr hq).symm, (neg_ne_zero.mpr hr).symm]

theorem coeff_high_ne_zero (m : ℕ) (p q r : Mode) : fourier (initial m p q r) q ≠ 0 := by
  rw [initial_coeff, coefficients, Complex.ofReal_ne_zero]
  have hx := high_pos m q
  have hq : spike q q = 1 := by simp [spike]
  have he : 0 < amplitude p q r (high m q) q := by
    rw [amplitude, hq, mul_one]
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (spike_nonneg _ _) hx)
      (mul_nonneg hx.le (spike_nonneg _ _))
  exact he.ne'

/-- At every exponent one can keep the Wiener control and Sobolev energy
bounded by constants independent of the frequency floor. The high pair q
has an actual nonzero Fourier coefficient. -/
theorem data (hα : 1 < α) (hu : α < 2) (hm : 2 ≤ m) (N : ℝ) :
    ∃ f : Field, Datum f ∧
      (∃ p q r : Mode, p+q+r=0 ∧ freq p = 1 ∧ N ≤ freq q ∧
        f = initial m p q r ∧ fourier f q ≠ 0) ∧
      wiener α f ≠ ⊤ ∧ (wiener α f).toReal ≤ 12 ∧ hsEnergy m (fourier f) ≤ cap m ∧
      2 * (m : ℝ) ≤ energyRate α m (fourier f) := by
  obtain ⟨p,q,r,h,hp,hN,hpq,hqr,hlo⟩ :=
    cycle_nonuniform_at_two hα hu (le_trans (by decide : 1 ≤ 2) hm) N
  rw [hp, Real.one_rpow, mul_one] at hlo
  have hp₀ := nonzero hp.ge
  have hq₀ := nonzero (hp.ge.trans hpq)
  have hr₀ := nonzero ((hp.ge.trans hpq).trans hqr)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hw : wedge p q ≠ 0 := by
    intro hw
    have hh : 0 < hsWeight m q := by unfold hsWeight; positivity
    rw [cycle, hw, zero_mul] at hlo
    exact (not_le_of_gt (mul_pos (half_pos hm') hh)) hlo
  have hd := datum m hp₀ hq₀ hr₀
  refine ⟨_, hd, ⟨p,q,r,h,hp,hN,rfl,coeff_high_ne_zero _ _ _ _⟩,
    Wiener.finite hα hu.le hd.regular, ?_, ?_, ?_⟩
  · rw [← Wiener.tsum_eq hα hu.le hd.regular, initial_coeff]
    exact control_bound hu.le hm h hp hpq hqr
  · rw [initial_coeff]
    exact energy_bound m h hp hpq hqr hw
  · rw [initial_coeff, rate_eq hu.le m _ h hp₀ hq₀]
    have hh := mul_le_mul_of_nonneg_right hlo (sq_nonneg (high m q))
    rw [mul_assoc, mul_comm (hsWeight m q), high_normalized] at hh
    linarith only [hh]

/-- Right derivative at the initial time, taken within the actual closed solution. -/
theorem right_derivative (h : Solves α f S θ u) (m : ℕ) :
    derivWithin (fun t => hsEnergy m (fourier (θ t))) (Icc 0 S) 0 =
      energyRate α m (fourier f) := by
  have hz : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr h.positive.le
  have hd := (h.hs_derivative m hz).derivWithin (uniqueDiffOn_Icc h.positive 0 hz)
  rwa [h.initial] at hd

/-- The obstruction also occurs at positive times as close to the initial
time as desired. This uses the one-sided derivative and the mean value
theorem, so no continuity of the derivative at zero is needed. -/
theorem interior (hα : 1 < α) (hu : α ≤ 2) (h : Solves α f S θ u) (hm : 2 ≤ m)
    (ha : (wiener α f).toReal ≤ 12) (he : hsEnergy m (fourier f) ≤ cap m)
    (hd : 2 * (m : ℝ) ≤ energyRate α m (fourier f))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ioo 0 S, t < ε ∧ wiener α (θ t) ≠ ⊤ ∧ (wiener α (θ t)).toReal < 13 ∧
      hsEnergy m (fourier (θ t)) < cap m + 1 ∧
      (m : ℝ) < deriv (fun s => hsEnergy m (fourier (θ s))) t := by
  let E : ℝ → ℝ := fun s => hsEnergy m (fourier (θ s))
  have hz : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr h.positive.le
  have hright : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 S] 0 :=
    nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT h.positive) Ioc_subset_Icc_self)
  have hc : ContinuousOn E (Icc 0 S) := h.hs_continuous m
  have hw := Wiener.continuousOn hα hu
    (show UniformDecay.Regular S θ from ⟨h.positive, h.smooth, h.periodic⟩)
  have hw₀ : (wiener α (θ 0)).toReal < 13 := by rw [h.initial]; linarith
  have he₀ : E 0 < cap m + 1 := by unfold E; rw [h.initial]; linarith
  have h₁ := ((hw 0 hz).tendsto.mono_left hright).eventually (gt_mem_nhds hw₀)
  have h₂ := ((hc 0 hz).tendsto.mono_left hright).eventually (gt_mem_nhds he₀)
  have h' := (HasDerivWithinAt.Ioi_iff_Ioo h.positive).mp
    ((h.hs_derivative m hz).mono Ioo_subset_Icc_self)
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi (0:ℝ))).mp h'
  have hrate : (m : ℝ) < energyRate α m (fourier (θ 0)) := by
    rw [h.initial]
    have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    linarith only [hm',hd]
  have h₃ := hslope.eventually (lt_mem_nhds hrate)
  obtain ⟨δ,hδ,hall⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset
    (lt_min h.positive hε)).mp (h₁.and (h₂.and h₃))
  obtain ⟨b,hb,hbδ⟩ := exists_between hδ.1
  have hbS := hbδ.trans_le (hδ.2.trans (min_le_left _ _))
  have hdom : Icc 0 b ⊆ Icc 0 S := Icc_subset_Icc_right hbS.le
  have hf : DifferentiableOn ℝ E (Ioo 0 b) := by
    intro t ht
    exact (h.hs_derivative m (hdom (Ioo_subset_Icc_self ht))).differentiableWithinAt.mono
      (Ioo_subset_Icc_self.trans hdom)
  obtain ⟨t,ht,heq⟩ := exists_deriv_eq_slope' E hb (hc.mono hdom) hf
  have htδ : t ∈ Ioo 0 δ := ⟨ht.1, ht.2.trans hbδ⟩
  have htS : t ∈ Ioo 0 S := ⟨ht.1, ht.2.trans hbS⟩
  refine ⟨t,htS,htδ.2.trans_le (hδ.2.trans (min_le_right _ _)),
    Wiener.finite hα hu (Lifetime.slice h (Ioo_subset_Icc_self htS)), (hall htδ).1,
    (hall htδ).2.1, ?_⟩
  exact lt_of_lt_of_eq (show (m:ℝ) < slope E 0 b from (hall ⟨hb,hbδ⟩).2.2) heq.symm

/-- A real smooth solution on the original torus witnesses the obstruction.
The datum may depend on the exponent, the order and the frequency floor.
Every displayed quantity refers to that one solution. -/
theorem solution (hα : 1 < α) (hu : α < 2) (hm : 2 ≤ m) (N : ℝ) :
    ∃ f θ u S, Datum f ∧ Maximal α f θ u ∧ Solves α f S θ u ∧
      (∃ p q r : Mode, p+q+r=0 ∧ freq p = 1 ∧ N ≤ freq q ∧
        f = initial m p q r ∧ fourier f q ≠ 0) ∧
      wiener α f ≠ ⊤ ∧ (wiener α f).toReal ≤ 12 ∧ hsEnergy m (fourier f) ≤ cap m ∧
      2 * (m : ℝ) ≤ derivWithin (fun s => hsEnergy m (fourier (θ s))) (Icc 0 S) 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo 0 S, t < ε ∧ wiener α (θ t) ≠ ⊤ ∧
        (wiener α (θ t)).toReal < 13 ∧ hsEnergy m (fourier (θ t)) < cap m + 1 ∧
        (m : ℝ) < deriv (fun s => hsEnergy m (fourier (θ s))) t := by
  obtain ⟨f,hf,hsp,hfin,ha,he,hd⟩ := data hα hu hm N
  obtain ⟨θ,u,hmax,_⟩ := localTheory hα hu.le f hf.regular
  have h₀ : ENNReal.ofReal 0 < lifetime α f := by simpa using hmax.positive
  obtain ⟨S,hS,hthrough⟩ := Lifetime.lt_lifetime_iff.mp h₀
  have h := hmax.solves S hS (hmax.extendible S hthrough)
  refine ⟨f,θ,u,S,hf,hmax,h,hsp,hfin,ha,he,?_,fun _ hε => interior hα hu.le h hm ha he hd hε⟩
  rwa [right_derivative h]

/-- Even if the inequality is required only in the interior, its coefficient
cannot tend to zero for the fixed-order Sobolev estimate. It suffices to
test the signed derivative on real smooth mean-zero solutions. -/
theorem no_vanishing_prefactor (hm : 2 ≤ m) {c : ℝ → ℝ} (hc : Tendsto c (𝓝[<] 2) (𝓝 0)) :
    ¬ ∀ᶠ α : ℝ in 𝓝[<] 2, ∀ f S θ u, Datum f → Solves α f S θ u → ∀ t ∈ Ioo 0 S,
        deriv (fun s => hsEnergy m (fourier (θ s))) t ≤
          c α * (wiener α (θ t)).toReal * hsEnergy m (fourier (θ t)) := by
  intro h
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hcap := cap_pos m
  let B := (m:ℝ) / (13 * (cap m + 1))
  have hB : 0 < B := by unfold B; positivity
  have hα : ∀ᶠ α : ℝ in 𝓝[<] 2, α ∈ Ioo 1 2 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨α,hα',hc',h'⟩ := (hα.and ((hc.eventually (gt_mem_nhds hB)).and h)).exists
  obtain ⟨f,θ,u,S,hf,_,hs,_,_,_,_,_,ht⟩ := solution hα'.1 hα'.2 hm 1
  obtain ⟨t,ht,_,_,ha,he,hd⟩ := ht 1 one_pos
  have hb : c α ≤ B := le_of_lt hc'
  apply (not_le.mpr hd)
  refine (h' f S θ u hf hs t ht).trans ?_
  have hn : 0 ≤ hsEnergy m (fourier (θ t)) :=
    tsum_nonneg (fun k => mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _))
  have hA : c α * (wiener α (θ t)).toReal ≤ B * 13 :=
    mul_le_mul hb ha.le ENNReal.toReal_nonneg hB.le
  exact (mul_le_mul hA he.le hn (by positivity)).trans_eq (by
    rw [mul_assoc]
    unfold B
    exact div_mul_cancel₀ _ (by positivity))

end GsqgSingular.RateExample
