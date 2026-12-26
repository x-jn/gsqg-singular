module

public import GsqgSingular.Stability
public import GsqgSingular.WeightedSymbol

@[expose] public section

/-!
# Localizing the periodic quadratic drift

A cutoff χ is inserted on both slots of the unweighted form. Commuting
one copy through D costs a Wiener seminorm of order α−1 of χ and no
derivative of the error. The two different error norms are kept visible.
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff

namespace GsqgSingular.WeightedDrift

variable {α : ℝ} {e f χ W : Field}

private theorem product_reg (hf : SmoothPeriodic f) (he : SmoothPeriodic e) :
    SmoothPeriodic (fun x => f x * e x) :=
  ⟨hf.1.mul he.1, fun x k => congrArg₂ (· * ·) (hf.2 x k) (he.2 x k)⟩

/-- At order α−1 the cutoff seminorm is the ordinary convergent series. -/
theorem cutoff_hasSum (hα : 1 < α) (hu : α ≤ 2) (hχ : SmoothPeriodic χ) :
    HasSum (fun p => freq p ^ (α - 1) * ‖fourier χ p‖) (wiener (α - 1) χ).toReal := by
  have hn (k : Mode) := mul_nonneg (Wiener.power_nonneg (α - 1) k)
    (norm_nonneg (fourier χ k))
  have hs := (Wiener.summable hα hu hχ).of_nonneg_of_le hn (by
    intro k
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases hk : k = 0
    · simp [hk, Real.zero_rpow (sub_pos.mpr hα).ne', Real.zero_rpow (zero_lt_one.trans hα).ne']
    exact Real.rpow_le_rpow_of_exponent_le (one_le_freq hk) (sub_le_self _ zero_le_one))
  have h : wiener (α - 1) χ =
      ENNReal.ofReal (∑' k, freq k ^ (α - 1) * ‖fourier χ k‖) := by
    rw [wiener, ENNReal.ofReal_tsum_of_nonneg hn hs]
    apply tsum_congr
    intro k
    by_cases hk : k = 0
    · simp [hk, Real.zero_rpow (sub_pos.mpr hα).ne']
    rw [ite_eq_right hk, freq_rpow]
  rw [h, ENNReal.toReal_ofReal (tsum_nonneg hn)]
  exact hs.hasSum

/-- Cauchy--Schwarz on arbitrary finite sets before taking the sum over
lattice pairs. This yields absolute convergence at the same time. -/
private theorem sum_estimate {ι : Type} {F G : ι → ℝ} {a : ι → ℂ} {A B : ℝ}
    (hF : HasSum F A) (hG : HasSum G B)
    (hFn : ∀ i, 0 ≤ F i) (hGn : ∀ i, 0 ≤ G i)
    (ha : ∀ i, ‖a i‖ ≤ 2 * (√(F i) * √(G i))) :
    Summable a ∧ ‖∑' i, a i‖ ≤ 2 * (√A * √B) := by
  have hs (s : Finset ι) : ∑ i ∈ s, ‖a i‖ ≤ 2 * (√A * √B) := by
    calc
      _ ≤ ∑ i ∈ s, 2 * (√(F i) * √(G i)) := Finset.sum_le_sum fun i _ => ha i
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ zero_le_two
        have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => √(F i)) (fun i => √(G i))
        simp only [fun i => Real.sq_sqrt (hFn i), fun i => Real.sq_sqrt (hGn i)] at h
        apply h.trans
        have h₁ := hF.summable.sum_le_tsum s (fun i _ => hFn i)
        have h₂ := hG.summable.sum_le_tsum s (fun i _ => hGn i)
        rw [hF.tsum_eq] at h₁
        rw [hG.tsum_eq] at h₂
        exact mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h := summable_of_sum_le (fun i => norm_nonneg (a i)) hs
  exact ⟨h.of_norm, (norm_tsum_le_tsum_norm h).trans (h.tsum_le_of_sum_le hs)⟩

/-- k is the test frequency, q the cutoff frequency, and −k−q the input. -/
private def piece (d : Mode → ℝ) (f χ e : Field) (x : Mode × Mode) : ℂ :=
  fourier f x.1 * (Complex.I * ((d (-x.1) - d (-x.1 - x.2) : ℝ) : ℂ) *
    fourier χ x.2 * fourier e (-x.1 - x.2))

private theorem piece_estimate {d : Mode → ℝ} (hα : 1 < α) (hu : α ≤ 2)
    (hd : ∀ p k, |d p - d k| ≤ 2 * freq (k - p) ^ (α - 1))
    (hf : SmoothPeriodic f) (hχ : SmoothPeriodic χ) (he : SmoothPeriodic e) :
    Summable (piece d f χ e) ∧
    ‖∑' x, piece d f χ e x‖ ≤ 2 * (wiener (α - 1) χ).toReal *
      √(mean (fun x => f x ^ 2)) * √(mean (fun x => e x ^ 2)) := by
  let b (q : Mode) := freq q ^ (α - 1) * ‖fourier χ q‖
  let B := (wiener (α - 1) χ).toReal
  have hn (q : Mode) : 0 ≤ b q := mul_nonneg (Wiener.power_nonneg _ _) (norm_nonneg _)
  have hb : HasSum b B := cutoff_hasSum hα hu hχ
  have hsum {v : Field} (hv : SmoothPeriodic v) :
      HasSum (fun x : Mode × Mode => ‖fourier v x.1‖ ^ 2 * b x.2)
        (mean (fun y => v y ^ 2) * B) :=
    (Parseval.parseval hv.1.continuous).mul hb
      ((Parseval.parseval hv.1.continuous).summable.mul_of_nonneg hb.summable
        (fun _ => sq_nonneg _) hn)
  have hG : HasSum (fun x : Mode × Mode => ‖fourier e (-x.1 - x.2)‖ ^ 2 * b x.2)
      (mean (fun y => e y ^ 2) * B) := by
    have h := (Equiv.prodCongrLeft (fun q : Mode => Equiv.subLeft (-q))).hasSum_iff.mpr (hsum he)
    refine h.congr_fun ?_
    rintro ⟨k,q⟩
    change ‖fourier e (-k - q)‖ ^ 2 * b q = ‖fourier e (-q - k)‖ ^ 2 * b q
    rw [sub_eq_add_neg, add_comm, sub_eq_add_neg]
  have hbound (x : Mode × Mode) :
      ‖piece d f χ e x‖ ≤
        2 * (√(‖fourier f x.1‖ ^ 2 * b x.2) * √(‖fourier e (-x.1 - x.2)‖ ^ 2 * b x.2)) := by
    obtain ⟨k,q⟩ := x
    have hgap := hd (-k-q) (-k)
    rw [sub_sub_cancel, abs_sub_comm] at hgap
    simp only [piece, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, one_mul,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    calc
      _ ≤ ‖fourier f k‖ * (2 * freq q ^ (α - 1) * ‖fourier χ q‖ * ‖fourier e (-k-q)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hgap (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
      _ = 2 * (‖fourier f k‖ * ‖fourier e (-k-q)‖ * (√(b q) * √(b q))) := by
        rw [Real.mul_self_sqrt (hn q)]
        unfold b
        ring
      _ = _ := by ring
  have h := sum_estimate (hsum hf) hG
    (fun x => mul_nonneg (sq_nonneg _) (hn x.2))
    (fun x => mul_nonneg (sq_nonneg _) (hn x.2)) hbound
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  rw [mul_comm (mean _) B, mul_comm (mean _) B, Real.sqrt_mul hB, Real.sqrt_mul hB] at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  calc
    _ = 2 * (√B * √B) * √(mean (fun y => f y ^ 2)) * √(mean (fun y => e y ^ 2)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hB]

/-- A directional multiplier with symbol i d acts on e and χe. Its
commutator [D,χ] is bounded in duality against any smooth test field.
No derivative falls on f or e. -/
theorem component_commutator {d : Mode → ℝ} {U V : Field}
    (hα : 1 < α) (hu : α ≤ 2)
    (hd : ∀ p k, |d p - d k| ≤ 2 * freq (k - p) ^ (α - 1))
    (hf : SmoothPeriodic f) (hχ : SmoothPeriodic χ) (he : SmoothPeriodic e)
    (hU : Continuous U) (hV : Continuous V)
    (h₁ : ∀ k, fourier U k = Complex.I * d k * fourier e k)
    (h₂ : ∀ k, fourier V k = Complex.I * d k * fourier (fun x => χ x * e x) k) :
    |∫ x in cell, f x * (V x - χ x * U x)| ≤
      2 * (wiener (α - 1) χ).toReal * √(∫ x in cell, f x ^ 2) * √(∫ x in cell, e x ^ 2) := by
  let Z : Field := fun x => V x - χ x * U x
  have hz : Continuous Z := hV.sub (hχ.1.continuous.mul hU)
  obtain ⟨hs, hb⟩ := piece_estimate hα hu hd hf hχ he
  have hsum (k : Mode) :
      HasSum (fun q => piece d f χ e (k,q)) (fourier f k * fourier Z (-k)) := by
    rw [show fourier Z (-k) = fourier V (-k) - fourier (fun x => χ x * U x) (-k)
        from Parseval.fourier_sub hV (hχ.1.continuous.mul hU) (-k), h₂]
    refine ((((Interaction.product_hasSum hχ he.1.continuous (-k)).mul_left
      (Complex.I * d (-k))).sub (Interaction.product_hasSum hχ hU (-k))).mul_left
        (fourier f k)).congr_fun ?_
    intro q
    simp only [piece, h₁, Complex.ofReal_sub]
    ring
  have h₀ := Interaction.product_hasSum hf hz 0
  simp only [FourierUnique.fourier_zero, zero_sub] at h₀
  have ht : HasSum (fun k => fourier f k * fourier Z (-k))
      (∑' x, piece d f χ e x) := hs.hasSum.prod_fiberwise hsum
  have hc : 0 < ((2 * π) ^ 2)⁻¹ := by positivity
  rw [ht.unique h₀, Complex.norm_real, Real.norm_eq_abs] at hb
  simp only [mean, abs_mul, abs_of_pos hc, Real.sqrt_mul hc.le] at hb
  apply le_of_mul_le_mul_left _ hc
  apply hb.trans_eq
  calc
    _ = (√(((2 * π) ^ 2)⁻¹) * √(((2 * π) ^ 2)⁻¹)) *
        (2 * (wiener (α - 1) χ).toReal * √(∫ x in cell, f x ^ 2) *
          √(∫ x in cell, e x ^ 2)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hc.le]

variable {U V : Point → Point}

/-- The first velocity component has directional symbol −k₂. -/
theorem first_commutator (hα : 1 < α) (hu : α ≤ 2) (hf : SmoothPeriodic f)
    (hχ : SmoothPeriodic χ) (he : SmoothPeriodic e) (hU : Continuous U) (hV : Continuous V)
    (hl : VelocityLaw α e U) (hl' : VelocityLaw α (fun x => χ x * e x) V) :
    |∫ x in cell, f x * ((V x).1 - χ x * (U x).1)| ≤
      2 * (wiener (α - 1) χ).toReal * √(∫ x in cell, f x ^ 2) * √(∫ x in cell, e x ^ 2) := by
  refine component_commutator (d := fun k => Synthesis.west k * symbol α k)
    hα hu (abs_west_gap_le hα hu) hf hχ he hU.fst hV.fst ?_ ?_
  · intro k
    rw [(hl k).1, Synthesis.west]
    push_cast
    ring
  · intro k
    rw [(hl' k).1, Synthesis.west]
    push_cast
    ring

/-- The second velocity component has directional symbol k₁. -/
theorem second_commutator (hα : 1 < α) (hu : α ≤ 2) (hf : SmoothPeriodic f)
    (hχ : SmoothPeriodic χ) (he : SmoothPeriodic e) (hU : Continuous U) (hV : Continuous V)
    (hl : VelocityLaw α e U) (hl' : VelocityLaw α (fun x => χ x * e x) V) :
    |∫ x in cell, f x * ((V x).2 - χ x * (U x).2)| ≤
      2 * (wiener (α - 1) χ).toReal * √(∫ x in cell, f x ^ 2) * √(∫ x in cell, e x ^ 2) := by
  refine component_commutator (d := fun k => Synthesis.north k * symbol α k)
    hα hu (abs_north_gap_le hα hu) hf hχ he hU.snd hV.snd ?_ ?_
  · intro k
    rw [(hl k).2, Synthesis.north]
    push_cast
    ring
  · intro k
    rw [(hl' k).2, Synthesis.north]
    push_cast
    ring

private theorem sq_product {d : Field} (hf : Continuous f) (hd : Continuous d)
    {K : ℝ} (hK : 0 ≤ K) (hbd : ∀ x ∈ cell, f x ≠ 0 → |d x| ≤ K) :
    √(∫ x in cell, (f x * d x) ^ 2) ≤ K * √(∫ x in cell, f x ^ 2) := by
  have hn : 0 ≤ ∫ x in cell, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hK (Real.sqrt_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt hn, ← integral_const_mul]
  refine setIntegral_mono_on
    (((hf.mul hd).pow 2).continuousOn.integrableOn_compact Gradient.cell_compact)
    ((continuous_const.mul (hf.pow 2)).continuousOn.integrableOn_compact Gradient.cell_compact)
    measurableSet_Icc ?_
  intro x hx
  by_cases h : f x = 0
  · simp [h]
  rw [mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hbd x hx h).trans (le_abs_self _)))
    (sq_nonneg _)

/-- Local quadratic drift with a global commutator error. Only
the two weighted directional derivatives of W enter that error. -/
theorem localized (hα : 1 < α) (hu : α ≤ 2) (hχ : SmoothPeriodic χ)
    (he : SmoothPeriodic e) (hW : SmoothPeriodic W) (hU : Continuous U)
    (hl : VelocityLaw α e U) :
    |∫ x in cell, 2 * χ x ^ 2 * e x * -(fderiv ℝ W x (U x))| ≤
      (2 - α) * (wiener α W).toReal * (∫ x in cell, (χ x * e x) ^ 2) +
      4 * (wiener (α - 1) χ).toReal *
        (√(∫ x in cell, (χ x * e x * fderiv ℝ W x (1,0)) ^ 2) +
         √(∫ x in cell, (χ x * e x * fderiv ℝ W x (0,1)) ^ 2)) *
        √(∫ x in cell, e x ^ 2) := by
  let a : Field := fun x => χ x * e x
  let V := Synthesis.velocity α a
  let R := fun x => 2 * a x * -(fderiv ℝ W x (V x))
  let d₁ := fun x => fderiv ℝ W x (1,0)
  let d₂ := fun x => fderiv ℝ W x (0,1)
  let T₁ := fun x => a x * d₁ x * ((V x).1 - χ x * (U x).1)
  let T₂ := fun x => a x * d₂ x * ((V x).2 - χ x * (U x).2)
  have ha : SmoothPeriodic a := product_reg hχ he
  have hd₁ : SmoothPeriodic d₁ := Decay.smooth_periodic_deriv hW _
  have hd₂ : SmoothPeriodic d₂ := Decay.smooth_periodic_deriv hW _
  have hV : ContDiff ℝ ∞ V := Synthesis.velocity_smooth hu ha
  have hl' : VelocityLaw α a V := Synthesis.velocity_law hu ha
  have hr : Continuous R :=
    (continuous_const.mul ha.1.continuous).mul
      ((hW.1.continuous_fderiv (by simp)).clm_apply hV.continuous).neg
  have ht₁ : Continuous T₁ := (ha.1.continuous.mul hd₁.1.continuous).mul
    (hV.continuous.fst.sub (hχ.1.continuous.mul hU.fst))
  have ht₂ : Continuous T₂ := (ha.1.continuous.mul hd₂.1.continuous).mul
    (hV.continuous.snd.sub (hχ.1.continuous.mul hU.snd))
  have hi : IntegrableOn (fun x => 2 * (T₁ x + T₂ x)) cell :=
    ((continuous_const.mul (ht₁.add ht₂)).continuousOn.integrableOn_compact Gradient.cell_compact)
  have hsplit :
      (∫ x in cell, 2 * χ x ^ 2 * e x * -(fderiv ℝ W x (U x))) =
      (∫ x in cell, R x) + 2 * ((∫ x in cell, T₁ x) + ∫ x in cell, T₂ x) := by
    rw [← integral_add (ht₁.continuousOn.integrableOn_compact Gradient.cell_compact)
        (ht₂.continuousOn.integrableOn_compact Gradient.cell_compact), ← integral_const_mul,
      ← integral_add (hr.continuousOn.integrableOn_compact Gradient.cell_compact) hi]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [R, T₁, T₂, d₁, d₂, a]
    rw [EnergyUnique.gradient_components _ (U x), EnergyUnique.gradient_components _ (V x)]
    ring
  have hmain := Stability.drift_estimate hα hu ha hW hV (Synthesis.velocity_periodic α a) hl'
  have hb₁ := first_commutator hα hu (product_reg ha hd₁) hχ he hU hV.continuous hl hl'
  have hb₂ := second_commutator hα hu (product_reg ha hd₂) hχ he hU hV.continuous hl hl'
  rw [hsplit]
  apply (abs_add_le _ _).trans
  refine add_le_add hmain ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hb₁ hb₂)) zero_le_two).trans_eq
  dsimp only [a, d₁, d₂]
  ring

/-- A support-sensitive form using only a first derivative bound on the
region tested by χ, besides the unweighted Wiener seminorm. -/
theorem localized_bound (hα : 1 < α) (hu : α ≤ 2) (hχ : SmoothPeriodic χ)
    (he : SmoothPeriodic e) (hW : SmoothPeriodic W) (hU : Continuous U)
    (hl : VelocityLaw α e U) {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ x ∈ cell, χ x ≠ 0 →
      |fderiv ℝ W x (1,0)| ≤ K ∧ |fderiv ℝ W x (0,1)| ≤ K) :
    |∫ x in cell, 2 * χ x ^ 2 * e x * -(fderiv ℝ W x (U x))| ≤
      (2 - α) * (wiener α W).toReal * (∫ x in cell, (χ x * e x) ^ 2) +
      8 * (wiener (α - 1) χ).toReal * K *
        √(∫ x in cell, (χ x * e x) ^ 2) * √(∫ x in cell, e x ^ 2) := by
  have ha := (product_reg hχ he).1.continuous
  have h₁ := sq_product ha (Decay.smooth_periodic_deriv hW (1,0)).1.continuous hK
    (fun x hx hne => (hbd x hx (left_ne_zero_of_mul hne)).1)
  have h₂ := sq_product ha (Decay.smooth_periodic_deriv hW (0,1)).1.continuous hK
    (fun x hx hne => (hbd x hx (left_ne_zero_of_mul hne)).2)
  apply (localized hα hu hχ he hW hU hl).trans
  refine add_le_add le_rfl ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (show 0 ≤ 4 * (wiener (α - 1) χ).toReal by positivity)).trans_eq
  ring

end GsqgSingular.WeightedDrift
