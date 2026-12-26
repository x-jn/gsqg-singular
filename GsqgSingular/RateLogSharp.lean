/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RateLogLower

@[expose] public section

/-!
# Sharp logarithmic power for the endpoint estimate

For every fixed integer order m ≥ 2, a radial weight
C (1 + log(1 + |k|²))^γ admits a uniform endpoint gain 2 - α
exactly for γ ≥ 1. The sufficient constant is 4^m and the bound
holds for the absolute derivative on the entire range 1 < α ≤ 2.
-/

noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace GsqgSingular.RateExample
open Galerkin LogTriad

variable {α S t γ : ℝ} {m : ℕ} {p q r : Mode} {f : Field}

def logWeight (C γ x : ℝ) : ℝ := C * (1 + Real.log (1 + x^2)) ^ γ

/-- Every real logarithmic power is summable on every smooth periodic field. -/
theorem summable_log (C γ : ℝ) (m : ℕ) (hf : SmoothPeriodic f) :
    Summable (weightedTerms (logWeight C γ) m f) := by
  obtain ⟨n,hn⟩ := exists_nat_gt γ
  refine Summable.of_norm_bounded ((Wiener.summable_hs hf (n+m)).mul_left |C|) ?_
  intro k
  have hb : factor k ^ γ ≤ (1 + freq k ^ 2)^n := by
    refine (Real.rpow_le_rpow_of_exponent_le (one_le_factor k) hn.le).trans ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (factor_pos k).le (LogRate.factor_bound k) _
  change ‖C * factor k ^ γ * (hsWeight m k * ‖fourier f k‖ ^ 2)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (factor_pos k).le γ),
    abs_of_nonneg (mul_nonneg (Triad.weight_nonneg m k) (sq_nonneg ‖fourier f k‖))]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (abs_nonneg C))
    (mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _))).trans_eq ?_
  rw [hsWeight,hsWeight,pow_add]
  ring

private def v (m : ℕ) (k : Mode) : ℝ := 4^m * factor k * hsWeight m k
private def low (α : ℝ) (a : Coeff) (k : Mode) : ℝ := freq k ^ α * ‖a k‖
private def highTerm (m : ℕ) (a : Coeff) (k : Mode) : ℝ := v m k * ‖a k‖^2

private theorem v_nonneg (m : ℕ) (k : Mode) : 0 ≤ v m k :=
  mul_nonneg (mul_nonneg (by positivity) (factor_pos k).le) (Triad.weight_nonneg _ _)

private theorem low_nonneg (α : ℝ) (a : Coeff) (k : Mode) : 0 ≤ low α a k :=
  mul_nonneg (Real.rpow_nonneg (freq_nonneg _) _) (norm_nonneg _)

private theorem high_nonneg (m : ℕ) (a : Coeff) (k : Mode) : 0 ≤ highTerm m a k :=
  mul_nonneg (v_nonneg _ _) (sq_nonneg _)

private theorem v_mono (m : ℕ) (h : freq q ≤ freq r) : v m q ≤ v m r :=
  mul_le_mul (mul_le_mul_of_nonneg_left (factor_le h) (by positivity)) (Triad.weight_le _ h)
    (Triad.weight_nonneg _ _) (mul_nonneg (by positivity) (factor_pos _).le)

private theorem ordered (hα : 1 < α) (hu : α ≤ 2) (m : ℕ)
    (h : p+q+r=0) (hpq : freq p ≤ freq q) (hqr : freq q ≤ freq r) :
    |cycle α m p q r| ≤ (2-α) * freq p ^ α * v m q := by
  by_cases hp : p = 0
  · have hzero : wedge p q = 0 := by simp [hp,wedge]
    rw [cycle,hzero,zero_mul,abs_zero]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (Real.rpow_nonneg (freq_nonneg _) _))
      (v_nonneg _ _)
  refine (Triad.bound hu m hp h hpq hqr (symbol_gap hu hp hpq).2 (abs_drift_le hα hu q p)).trans ?_
  have hh : ((4:ℝ)^m - 1) * ((2-α) * factor q) + (2-α) ≤
      (2-α) * (4^m * factor q) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (one_le_factor q))]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
    (Real.rpow_nonneg (freq_nonneg p) α)) (Triad.weight_nonneg m q)).trans_eq ?_
  unfold v
  ring

private def dominated (α : ℝ) (m : ℕ) (a : Coeff) (p q r : Mode) : Prop :=
  |cycle α m p q r| * ‖a p‖ * ‖a q‖ * ‖a r‖ ≤ (2-α) * ((4^0 / 2) *
    (low α a p * (highTerm m a q + highTerm m a r) +
     low α a q * (highTerm m a r + highTerm m a p) +
     low α a r * (highTerm m a p + highTerm m a q)))

private theorem ordered_product (hα : 1 < α) (hu : α ≤ 2) (m : ℕ) (a : Coeff)
    (h : p+q+r=0) (hpq : freq p ≤ freq q) (hqr : freq q ≤ freq r) :
    dominated α m a p q r := by
  have hpartials : 2 * v m q * ‖a q‖ * ‖a r‖ ≤ highTerm m a q + highTerm m a r := by
    unfold highTerm
    linarith only [mul_nonneg (v_nonneg m q) (sq_nonneg (‖a q‖ - ‖a r‖)),
      mul_le_mul_of_nonneg_right (v_mono m hqr) (sq_nonneg ‖a r‖)]
  have hmain := mul_le_mul_of_nonneg_left hpartials (low_nonneg α a p)
  have htotal := add_le_add_left
    (mul_nonneg (low_nonneg α a q) (add_nonneg (high_nonneg m a r) (high_nonneg m a p)))
    (low α a p * (highTerm m a q + highTerm m a r))
  have hrest := mul_nonneg (low_nonneg α a r) (add_nonneg (high_nonneg m a p) (high_nonneg m a q))
  have ht : low α a p * (2 * v m q * ‖a q‖ * ‖a r‖) ≤
      low α a p * (highTerm m a q + highTerm m a r) +
      low α a q * (highTerm m a r + highTerm m a p) +
      low α a r * (highTerm m a p + highTerm m a q) := by
    linarith only [hmain,htotal,hrest]
  have hmajor := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by norm_num : (0:ℝ) ≤ 4^0 / 2)) (sub_nonneg.mpr hu)
  have hbound := mul_le_mul_of_nonneg_right (ordered hα hu m h hpq hqr)
    (show 0 ≤ ‖a p‖ * ‖a q‖ * ‖a r‖ by positivity)
  unfold dominated
  refine (le_trans ?_ hmajor)
  unfold low
  linarith only [hbound]

private theorem product (hα : 1 < α) (hu : α ≤ 2) (m : ℕ) (a : Coeff)
    (h : p+q+r=0) : dominated α m a p q r := by
  have rot {x y z : Mode} (he : x+y+z=0) :
      dominated α m a x y z ↔ dominated α m a y z x := by
    unfold dominated
    rw [Triad.cycle_rot α m he]
    ring_nf
  have first {x y z : Mode} (he : x+y+z=0)
      (hxy : freq x ≤ freq y) (hxz : freq x ≤ freq z) :
      dominated α m a x y z := by
    rcases le_total (freq y) (freq z) with hyz | hzy
    · exact ordered_product hα hu m a he hxy hyz
    have he' : x+z+y=0 := by rwa [add_right_comm]
    have hswap : dominated α m a x y z ↔ dominated α m a x z y := by
      have he'' : y+x+z=0 := by rwa [add_comm y x]
      unfold dominated
      rw [Triad.cycle_swap α m x y z,Triad.cycle_rot α m he'']
      ring_nf
    exact hswap.mpr (ordered_product hα hu m a he' hxz hzy)
  have h' : q+r+p=0 := by rwa [add_comm _ p,←add_assoc]
  have h'' : r+p+q=0 := by rwa [add_assoc,add_comm r]
  rcases le_total (freq p) (freq q) with hpq|hqp
  · rcases le_total (freq p) (freq r) with hpr|hrp
    · exact first h hpq hpr
    · exact (rot h).mpr ((rot h').mpr (first h'' hrp (hrp.trans hpq)))
  · rcases le_total (freq q) (freq r) with hqr|hrq
    · exact (rot h).mpr (first h' hqr hqp)
    · exact (rot h).mpr ((rot h').mpr (first h'' (hrq.trans hqp) hrq))

/-- Absolute logarithmic estimate with the same order-dependent constant
as in the ordinary fixed-order estimate. -/
theorem abs_log_rate (hα : 1 < α) (hu : α ≤ 2) (m : ℕ) (hf : SmoothPeriodic f) :
    |energyRate α m (fourier f)| ≤ (2-α) * (wiener α f).toReal *
      ∑' k, weightedTerms (logWeight (4^m) 1) m f k := by
  let a := fourier f
  let X := ∑' k, weightedTerms (logWeight (4^m) 1) m f k
  have ha := Synthesis.moments hf
  have hb : HasSum (low α a) (control α a) := (Rate.summable_control hα hu ha).hasSum
  have hc : HasSum (highTerm m a) X := by
    refine (summable_log (4^m) 1 m hf).hasSum.congr_fun ?_
    intro k
    simp only [weightedTerms,logWeight,Real.rpow_one,highTerm,v,factor,a]
    ring
  have H := (Rate.separated hb hc (low_nonneg α a) (high_nonneg m a) 0).mul_left (2-α)
  have hh : |3 * energyRate α m a| ≤ (2-α) * (3 * (4^0 * control α a * X)) := by
    rw [← Real.norm_eq_abs]
    refine (Rate.hasSum_cycle hu m ha (Synthesis.fourier_symmetric _)).norm_le_of_bounded H ?_
    rintro ⟨p,q⟩
    simp only [Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)).trans ?_
    rw [norm_mul,norm_mul,← mul_assoc,← mul_assoc]
    exact product hα hu m a (Rate.resonance p q)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)] at hh
  rw [← Wiener.tsum_eq hα hu hf]
  change |energyRate α m a| ≤ (2-α) * control α a * X
  linarith only [hh]

/-- The sufficient constant is 4^m for every logarithmic power at least one.
This includes both endpoints of the time interval in the rate formula. -/
theorem abs_log_power (hα : 1 < α) (hu : α ≤ 2) (m : ℕ) (hf : SmoothPeriodic f)
    (hγ : 1 ≤ γ) :
    |energyRate α m (fourier f)| ≤ (2-α) * (wiener α f).toReal *
      ∑' k, weightedTerms (logWeight (4^m) γ) m f k := by
  refine (abs_log_rate hα hu m hf).trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (sub_nonneg.mpr hu) ENNReal.toReal_nonneg))
  apply (summable_log (4^m) 1 m hf).tsum_le_tsum _ (summable_log (4^m) γ m hf)
  intro k
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_factor k) hγ) (by positivity))
    (mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _))

/-- The estimate holds on the original PDE. -/
theorem log_power_upper (hα : 1 < α) (hu : α ≤ 2) (m : ℕ) (ht : t ∈ Ioo 0 S)
    (hγ : 1 ≤ γ) : WeightedEstimate (logWeight (4^m) γ) m S t α := by
  intro g θ u X _ _ h hsum
  have ht' := Ioo_subset_Icc_self ht
  rw [((h.hs_derivative m ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv,← hsum.tsum_eq]
  exact (le_abs_self _).trans (abs_log_power hα hu m (Lifetime.slice h ht') hγ)

private theorem lesser_power (C : ℝ) (hγ : γ < 1) :
    Tendsto (fun x => logWeight C γ x / Real.log x) atTop (𝓝 0) := by
  let L := fun x : ℝ => 1 + Real.log (1 + x^2)
  have hpos (x) : 0 < L x :=
    add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _)))
  have hL : Tendsto L atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ Real.tendsto_log_atTop
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (Real.log_le_log hx (show x ≤ 1 + x^2 by nlinarith [sq_nonneg (x - 1/2)])).trans
      (le_add_of_nonneg_left zero_le_one)
  have hlim := (tendsto_const_nhds (x:=|C| * 4)).mul
    (((tendsto_rpow_atTop (sub_pos.mpr hγ)).comp hL).inv_tendsto_atTop)
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with x hx
  have hx₀ := (Real.exp_pos 1).trans hx
  have hlog := (Real.lt_log_iff_exp_lt hx₀).mpr hx
  have hx₂ : 2 ≤ x := by linarith only [hx,Real.add_one_le_exp 1]
  have hx' : 1 + x^2 ≤ x^3 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx₂) (sq_nonneg x),hx₂]
  have hupper : L x ≤ 4 * Real.log x := by
    have hle := Real.log_le_log (by positivity) hx'
    rw [Real.log_pow,Nat.cast_ofNat] at hle
    unfold L
    linarith only [hle,hlog]
  have hxlog := zero_lt_one.trans hlog
  change ‖C * (L x)^γ / Real.log x‖ ≤ |C| * 4 * ((L x)^(1-γ))⁻¹
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hxlog,
    abs_of_nonneg (Real.rpow_nonneg (hpos x).le γ),
    Real.rpow_sub (hpos x),Real.rpow_one,inv_div,mul_div_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← mul_div_assoc,div_le_div_iff₀ hxlog (hpos x)]
  linarith only [mul_le_mul_of_nonneg_left hupper (Real.rpow_nonneg (hpos x).le γ)]

/-- Sharp threshold for every real logarithmic power. Even allowing a
coefficient depending on the observation interval and the observation
time cannot improve the threshold. -/
theorem log_power_iff (hm : 2 ≤ m) (ht : t ∈ Ioo 0 S) (γ : ℝ) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ α : ℝ in 𝓝[<] 2, WeightedEstimate (logWeight C γ) m S t α) ↔
      1 ≤ γ := by
  constructor
  · rintro ⟨C,_,h⟩
    exact le_of_not_gt fun hγ => no_sublog hm ht (lesser_power C hγ) h
  · intro hγ
    refine ⟨4^m,by positivity,?_⟩
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1:ℝ) < 2)] with α hα
    exact log_power_upper hα.1 hα.2.le m ht hγ

end GsqgSingular.RateExample
