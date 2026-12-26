/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RateSlice

@[expose] public section

/-!
# One logarithm is necessary in the endpoint estimate

Test the signed Sobolev derivative of the actual equation, at a prescribed
interior time of a prescribed closed solution interval. If the prefactor
is 2 - α, the additional radial weight in the energy cannot be sublogarithmic.
There are no regularity, monotonicity, or positivity assumptions on the
radial weight. A convergent weighted sum is required in the estimate.
All tests below have exactly six supported modes at the observation time.
-/

noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace GsqgSingular.RateExample
open Galerkin

variable {α S t : ℝ} {m n : ℕ} {p q r : Mode} {B : ℝ → ℝ} {f : Field}

def weightedTerms (B : ℝ → ℝ) (m : ℕ) (f : Field) (k : Mode) : ℝ :=
  B (freq k) * (hsWeight m k * ‖fourier f k‖ ^ 2)

/-- The estimate asks only about solutions for which the weighted sum
converges at the observation time. A constant factor can be included in B. -/
def WeightedEstimate (B : ℝ → ℝ) (m : ℕ) (S t α : ℝ) : Prop :=
  ∀ g θ u X, Datum g → Maximal α g θ u → Solves α g S θ u →
    HasSum (weightedTerms B m (θ t)) X →
      deriv (fun s => hsEnergy m (fourier (θ s))) t ≤
        (2 - α) * (wiener α (θ t)).toReal * X

/-- A bound for solutions on one specified interval yields an algebraic test
on every smooth datum. All three factors of the time rescaling cancel. -/
theorem WeightedEstimate.test (h : WeightedEstimate B m S t α) (hα : 1 < α) (hu : α ≤ 2)
    (ht : t ∈ Ioo 0 S) (hf : Datum f) (hs : Summable (weightedTerms B m f)) :
    energyRate α m (fourier f) ≤ (2 - α) * (wiener α f).toReal * ∑' k, weightedTerms B m f k := by
  obtain ⟨a,ha,g,θ,u,hg,hmax,ho,htf⟩ := small_scale hα hu hf ht
  have hsum : HasSum (weightedTerms B m (θ t)) (a^2 * ∑' k, weightedTerms B m f k) := by
    rw [htf]
    refine (hs.hasSum.mul_left _).congr_fun ?_
    intro k
    simp only [weightedTerms,Rescale.fourier_smul,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have hbound := h g θ u _ hg hmax ho hsum
  have hder := ((ho.hs_derivative m (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)).deriv
  rw [hder,htf,rate_smul,DatumScale.wiener_smul ha,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha.le] at hbound
  exact le_of_mul_le_mul_left (hbound.trans_eq (by ring)) (show 0 < a^3 by positivity)

private theorem symbol_gap (hα : α < 2) (hp : freq p = 1) (hq : 1 ≤ freq q)
    (hδ : (2 - α) * Real.log (freq q) ≤ 1) :
    (2 - α) * Real.log (freq q) / 2 ≤ symbol α p - symbol α q := by
  have hp₀ : p ≠ 0 := by intro e; simp [e,freq_zero] at hp
  have hq₀ : q ≠ 0 := by intro e; norm_num [e,freq_zero] at hq
  rw [symbol_eq_freq _ hp₀,hp,Real.one_rpow,symbol_eq_freq _ hq₀,
    Real.rpow_def_of_pos (zero_lt_one.trans_le hq),
    show Real.log (freq q) * (α - 2) = -((2 - α) * Real.log (freq q)) by ring,
    Real.exp_neg]
  let x := (2 - α) * Real.log (freq q)
  have hx : 0 ≤ x := mul_nonneg (sub_nonneg.mpr hα.le) (Real.log_nonneg hq)
  change x ≤ 1 at hδ
  have hb : (Real.exp x)⁻¹ ≤ 1 - x/2 := by
    rw [← one_div,div_le_iff₀ (Real.exp_pos x)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (by linarith))
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hδ)]
  change x / 2 ≤ 1 - (Real.exp x)⁻¹
  linarith only [hb]

/-- Logarithmic lower bound at scales below the saturation threshold. -/
theorem cycle_log_lower (hα : 1 < α) (hu : α < 2)
    (h : p+q+r=0) (hp : freq p = 1) (hpq : freq p ≤ freq q)
    (hgap : (m:ℝ) * hsWeight m q ≤ wedge p q * (hsWeight m r - hsWeight m q))
    (hδ : (2 - α) * Real.log (freq q) ≤ 1) :
    (2 - α) * ((m:ℝ) / 2 * Real.log (freq q) - 1) * hsWeight m q ≤ cycle α m p q r := by
  have hq := hp.ge.trans hpq
  have hW := Triad.weight_nonneg m q
  have hlo := mul_le_mul hgap (symbol_gap hu hp hq hδ)
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hu.le) (Real.log_nonneg hq)) (by norm_num))
    ((mul_nonneg (Nat.cast_nonneg _) hW).trans hgap)
  have hhi : wedge p q * (symbol α q - symbol α r) ≤ 2 - α := by
    have hd := abs_drift_le hα hu.le q p
    rw [drift,wedge_swap q p,add_comm q p,hp,Real.one_rpow,mul_one,neg_mul,abs_neg] at hd
    rw [eq_neg_of_add_eq_zero_right h,Constant.symbol_neg]
    exact (le_abs_self _).trans hd
  have hh := mul_le_mul hhi (sub_le_self (hsWeight m q) (Triad.weight_nonneg m p))
    (sub_nonneg.mpr (Triad.weight_le m hpq)) (sub_nonneg.mpr hu.le)
  rw [cycle]
  linarith only [hlo,hh]

/-- Two high frequencies used in the test. -/
def diagonal (n : ℕ) : Mode := (n,n)
def opposite (n : ℕ) : Mode := -((1,0) + diagonal n)

private theorem shape (hn : 1 ≤ (n:ℝ)) (m : ℕ) :
    (n:ℝ) ≤ freq (diagonal n) ∧ freq (diagonal n) ≤ freq (opposite n) ∧
    freq (opposite n) ≤ 3*n ∧ wedge (1,0) (diagonal n) ≠ 0 ∧
    (m:ℝ) * hsWeight m (diagonal n) ≤
      wedge (1,0) (diagonal n) * (hsWeight m (opposite n) - hsWeight m (diagonal n)) := by
  have hw : wedge (1,0) (diagonal n) = n := by simp [diagonal,wedge]
  have hq : freq (diagonal n) ^ 2 = 2 * (n:ℝ)^2 := by
    rw [freq_sq]
    simp only [diagonal,Int.cast_natCast]
    ring
  have hr : freq (opposite n) ^ 2 = 2*(n:ℝ)^2 + 2*n + 1 := by
    rw [freq_sq]
    simp only [opposite,diagonal,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add,
      Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_zero,Int.cast_natCast]
    ring
  have hn' := zero_lt_one.trans_le hn
  refine ⟨le_of_sq_le_sq ?_ (freq_nonneg _), le_of_sq_le_sq ?_ (freq_nonneg _),
    le_of_sq_le_sq ?_ (by positivity), hw.trans_ne hn'.ne', ?_⟩
  · rw [hq]; linarith [sq_nonneg (n:ℝ)]
  · rw [hq,hr]; linarith
  · rw [hr]; nlinarith only [hn]
  rw [hw,hsWeight,hsWeight,hq,hr]
  let x := 1 + 2 * (n:ℝ)^2
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : (1 + (n:ℝ)⁻¹) * x ≤ 1 + (2 * (n:ℝ)^2 + 2*n + 1) := by
    rw [add_mul,one_mul,← div_eq_inv_mul]
    have hdiv : x / n ≤ 2*n + 1 := by
      rw [div_le_iff₀ hn']
      unfold x
      linarith
    unfold x at *
    linarith only [hdiv]
  have hb := mul_le_mul_of_nonneg_right
    (one_add_mul_le_pow (by linarith only [inv_nonneg.mpr hn'.le] : (-2:ℝ) ≤ (n:ℝ)⁻¹) m)
    (pow_nonneg hx m)
  rw [← mul_pow] at hb
  have hc := mul_le_mul_of_nonneg_left (hb.trans (pow_le_pow_left₀ (by positivity) hy m)) hn'.le
  have he : (n:ℝ) * ((1 + (m:ℝ) * (n:ℝ)⁻¹) * x^m) = ((n:ℝ) + m) * x^m := by
    field_simp
  rw [he] at hc
  unfold x at hc
  linarith only [hc]

/-- The largest nonnegative observed radial weight on the test. -/
def peakWeight (B : ℝ → ℝ) (n : ℕ) : ℝ :=
  max 0 (max (B 1) (max (B (freq (diagonal n))) (B (freq (opposite n)))))

private theorem supported (B : ℝ → ℝ) (m n : ℕ) :
    let f := initial m (1,0) (diagonal n) (opposite n)
    Summable (weightedTerms B m f) ∧
    ∀ k, weightedTerms B m f k ≤ peakWeight B n * (hsWeight m k * ‖fourier f k‖ ^ 2) := by
  let p : Mode := (1,0)
  let q := diagonal n
  let r := opposite n
  let f := initial m p q r
  let s : Finset Mode := {p,-p,q,-q,r,-r}
  have hz (k : Mode) (hk : k ∉ s) : fourier f k = 0 := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [initial_coeff]
    simp [coefficients,amplitude,spike,hk.1,hk.2.1,hk.2.2.1,hk.2.2.2.1,
      hk.2.2.2.2.1,hk.2.2.2.2.2]
  change Summable (weightedTerms B m f) ∧
    ∀ k, weightedTerms B m f k ≤ peakWeight B n * (hsWeight m k * ‖fourier f k‖ ^ 2)
  constructor
  · exact summable_of_ne_finset_zero (s:=s) (fun k hk => by simp [weightedTerms,hz k hk])
  intro k
  by_cases hk : k ∈ s
  · apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _))
    have hp : freq p = 1 := by simp [p,freq]
    have h₁ : B 1 ≤ peakWeight B n := (le_max_left _ _).trans (le_max_right _ _)
    have h₂ : B (freq q) ≤ peakWeight B n :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h₃ : B (freq r) ≤ peakWeight B n :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    simp only [s,Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | assumption | (simp only [freq_neg,hp]; assumption)
  simp [weightedTerms,hz k hk]

/-- A quantitative test on the radii 1, √2 n and √(2n² + 2n + 1).
The exponent may be chosen after n. There is no exchange of two limits. -/
theorem necessary_log (hm : 2 ≤ m) (ht : t ∈ Ioo 0 S)
    (hest : ∀ᶠ α : ℝ in 𝓝[<] 2, WeightedEstimate B m S t α) (hn : 1 ≤ (n:ℝ)) :
    2 * (m:ℝ) * Real.log (freq (diagonal n)) - 4 ≤ 12 * cap m * peakWeight B n := by
  let p : Mode := (1,0)
  let q := diagonal n
  let r := opposite n
  let f := initial m p q r
  have hcont : Continuous (fun x : ℝ => (2-x) * Real.log (freq q)) := by fun_prop
  have hδ : ∀ᶠ α : ℝ in 𝓝[<] 2, (2 - α) * Real.log (freq q) < 1 :=
    (hcont.continuousWithinAt (s:=Iio 2) (x:=2)).tendsto.eventually
      (gt_mem_nhds (show (2-(2:ℝ)) * Real.log (freq q) < 1 by simp))
  have hα : ∀ᶠ α : ℝ in 𝓝[<] 2, α ∈ Ioo 1 2 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨α,hα',hsmall,hb⟩ := (hα.and (hδ.and hest)).exists
  have hpos := sub_pos.mpr hα'.2
  obtain ⟨hnq,hqr,_,hw,hgap⟩ := shape hn m
  have hp : freq p = 1 := by simp [p,freq]
  have h : p+q+r=0 := add_neg_cancel _
  have hpq : freq p ≤ freq q := hp.trans_le (hn.trans hnq)
  have nz (k : Mode) (hh : freq p ≤ freq k) : k ≠ 0 := by
    intro e
    rw [hp,e,freq_zero] at hh
    exact (not_le_of_gt zero_lt_one) hh
  have hp₀ := nz p le_rfl
  have hq₀ := nz q hpq
  have hf : Datum f := datum m hp₀ hq₀ (nz r (hpq.trans hqr))
  have hd : (2 - α) * (2 * (m:ℝ) * Real.log (freq q) - 4) ≤
      energyRate α m (fourier f) := by
    rw [initial_coeff,rate_eq hα'.2.le m _ h hp₀ hq₀]
    have hlo := mul_le_mul_of_nonneg_right
      (cycle_log_lower hα'.1 hα'.2 h hp hpq hgap hsmall.le) (sq_nonneg (high m q))
    rw [mul_assoc _ (hsWeight m q),mul_comm (hsWeight m q),high_normalized,mul_one] at hlo
    linarith only [hlo]
  have hA : (wiener α f).toReal ≤ 12 := by
    rw [← Wiener.tsum_eq hα'.1 hα'.2.le hf.regular,initial_coeff]
    exact control_bound hα'.2.le hm h hp hpq hqr
  have hE : hsEnergy m (fourier f) ≤ cap m := by
    rw [initial_coeff]
    exact energy_bound m h hp hpq hqr hw
  have hP : 0 ≤ peakWeight B n := le_max_left _ _
  obtain ⟨hs,hweight⟩ := supported B m n
  have hsum : (∑' k, weightedTerms B m f k) ≤ peakWeight B n * cap m := by
    have hle := hs.tsum_le_tsum hweight ((Wiener.summable_hs hf.regular m).mul_left _)
    rw [tsum_mul_left] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left hE hP)
  have hc := (hd.trans (hb.test hα'.1 hα'.2.le ht hf hs)).trans
    (mul_le_mul_of_nonneg_left hsum (mul_nonneg hpos.le ENNReal.toReal_nonneg))
  have he := hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hpos.le)
    (mul_nonneg hP (cap_pos m).le))
  exact le_of_mul_le_mul_left (he.trans_eq (by ring)) hpos

/-- No o(log) radial weight suffices for a uniform 2 - α gain, even at a
single prescribed positive time and even for the signed derivative. -/
theorem no_sublog (hm : 2 ≤ m) (ht : t ∈ Ioo 0 S)
    (hB : Tendsto (fun x => B x / Real.log x) atTop (𝓝 0)) :
    ¬ ∀ᶠ α : ℝ in 𝓝[<] 2, WeightedEstimate B m S t α := by
  intro hest
  let D := 12 * cap m
  have hD : 0 < D := mul_pos (by norm_num) (cap_pos m)
  let ε := 1 / (2 * D)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hB.eventually (gt_mem_nhds hε))
  obtain ⟨n,h⟩ := exists_nat_gt (max (max 3 N) (Real.exp (max 4 (B 1 * D))))
  have h₃ := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt h)
  have hNn := (le_max_right _ _).trans ((le_max_left _ _).trans h.le)
  have hn : 1 ≤ (n:ℝ) := by linarith only [h₃]
  have hn' := zero_lt_one.trans_le hn
  have hlog := (Real.lt_log_iff_exp_lt hn').mpr ((le_max_right _ _).trans_lt h)
  have h₄ := (le_max_left _ _).trans_lt hlog
  have h₁ := (le_max_right _ _).trans hlog.le
  obtain ⟨hq,hqr,hr,_,_⟩ := shape hn m
  have upper (x : ℝ) (hx : (n:ℝ) ≤ x) (hx' : x ≤ 3*n) :
      B x ≤ Real.log n / D := by
    have hx₀ : 0 < Real.log x := Real.log_pos (by linarith only [h₃,hx])
    have hxε : B x / Real.log x < ε := hN x (hNn.trans hx)
    have hxx : x ≤ (n:ℝ)^2 := hx'.trans (by nlinarith only [h₃])
    have hl := Real.log_le_log (hn'.trans_le hx) hxx
    rw [Real.log_pow, Nat.cast_ofNat] at hl
    refine ((div_lt_iff₀ hx₀).mp hxε).le.trans
      ((mul_le_mul_of_nonneg_left hl hε.le).trans_eq ?_)
    unfold ε
    ring
  have hpeak : peakWeight B n ≤ Real.log n / D :=
    max_le (div_nonneg (Real.log_nonneg hn) hD.le)
      (max_le ((le_div_iff₀ hD).mpr h₁) (max_le (upper _ hq (hqr.trans hr))
        (upper _ (hq.trans hqr) hr)))
  have hh : D * peakWeight B n ≤ Real.log n :=
    (mul_comm _ _).trans_le ((le_div_iff₀ hD).mp hpeak)
  have hlo := (necessary_log hm ht hest hn).trans hh
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hmul : 4 * Real.log n ≤ 2 * (m:ℝ) * Real.log (freq (diagonal n)) :=
    mul_le_mul (by linarith only [hm']) (Real.log_le_log hn' hq) (Real.log_nonneg hn) (by positivity)
  linarith only [hlo,hmul,h₄]

end GsqgSingular.RateExample
