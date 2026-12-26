/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.RateLower

@[expose] public section

/-!
# Strictly sub-endpoint continuation in H³

The price of passing from order four to order three is an exponent-dependent
constant, coming from a convergent two-dimensional lattice sum. This proof
uses the strict inequality α < 2 in that sum.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Wiener

variable {α T : ℝ} {θ : Path} {f : Field}

private theorem line {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℤ => 1 / (1 + |(n : ℝ)|)^p) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hp)
  apply Summable.of_nat_of_neg
  · simpa [add_comm] using h
  · simpa [add_comm] using h

private theorem plane {p : ℝ} (hp : 1 < p) :
    Summable (fun k : Mode => 1 / (Decay.weight k ^ 2) ^ p) := by
  have h := (line hp).mul_of_nonneg (line hp) (fun _ => by positivity) (fun _ => by positivity)
  refine h.of_nonneg_of_le (fun k => by positivity) ?_
  intro k
  rw [one_div_mul_one_div, ← Real.mul_rpow (by positivity) (by positivity)]
  apply one_div_le_one_div_of_le (by positivity)
  apply Real.rpow_le_rpow (by positivity) _ (zero_lt_one.trans hp).le
  rw [sq]
  apply mul_le_mul _ _ (by positivity) (Decay.weight_pos k).le
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · unfold Decay.weight
    rw [add_right_comm]
    exact le_add_of_nonneg_right (abs_nonneg _)

theorem summable_h3_factor (hu : α < 2) :
    Summable (fun k : Mode => (1 + freq k ^ 2) ^ (α - 3)) := by
  let p := 3 - α
  have hp : 1 < p := by dsimp [p]; linarith
  refine ((plane hp).mul_left ((3:ℝ) ^ p)).of_nonneg_of_le (fun _ => by positivity) ?_
  intro k
  have hw := Decay.weight_pos k
  rw [show α - 3 = -p by dsimp [p]; ring, Real.rpow_neg (by positivity), ← one_div,
    ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (weight_sq_le k) (zero_lt_one.trans hp).le

def embedding3 (α : ℝ) : ℝ :=
  Real.sqrt (∑' k : Mode, (1 + freq k ^ 2) ^ (α - 3))

theorem embedding3_nonneg (α : ℝ) : 0 ≤ embedding3 α := Real.sqrt_nonneg _

theorem sum_le_h3 (hα : 1 < α) (hu : α < 2) {a : Mode → ℂ}
    (ha : Summable (fun k => hsWeight 3 k * ‖a k‖ ^ 2)) (s : Finset Mode) :
    ∑ k ∈ s, freq k ^ α * ‖a k‖ ≤ embedding3 α * Real.sqrt (hsEnergy 3 a) := by
  let b (k : Mode) := Real.sqrt ((1 + freq k ^ 2) ^ (α - 3))
  let d (k : Mode) := Real.sqrt (hsWeight 3 k) * ‖a k‖
  have hb (k : Mode) : b k ^ 2 = (1 + freq k ^ 2) ^ (α - 3) := Real.sq_sqrt (by positivity)
  have hd (k : Mode) : d k ^ 2 = hsWeight 3 k * ‖a k‖ ^ 2 := by
    dsimp only [d]
    rw [mul_pow, Real.sq_sqrt (Triad.weight_nonneg _ _)]
  have hm (k : Mode) : freq k ^ α ≤ b k * Real.sqrt (hsWeight 3 k) := by
    apply (sq_le_sq₀ (power_nonneg _ _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [mul_pow, hb, Real.sq_sqrt (Triad.weight_nonneg _ _), hsWeight,
      ← Real.rpow_mul_natCast (show 0 ≤ freq k from Real.sqrt_nonneg _),
      mul_comm α, Real.rpow_natCast_mul (show 0 ≤ freq k from Real.sqrt_nonneg _),
      ← Real.rpow_natCast (1 + freq k ^ 2) 3, ← Real.rpow_add (by positivity)]
    norm_num
    exact Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_left zero_le_one)
      (zero_lt_one.trans hα).le
  have hb' : Real.sqrt (∑ k ∈ s, b k ^ 2) ≤ embedding3 α := by
    simp_rw [hb]
    exact Real.sqrt_le_sqrt ((summable_h3_factor hu).sum_le_tsum s (fun _ _ => by positivity))
  have hd' : Real.sqrt (∑ k ∈ s, d k ^ 2) ≤ Real.sqrt (hsEnergy 3 a) := by
    simp_rw [hd]
    exact Real.sqrt_le_sqrt (ha.sum_le_tsum s (fun k _ => by rw [← hd]; exact sq_nonneg _))
  calc
    _ ≤ ∑ k ∈ s, b k * d k := by
      refine Finset.sum_le_sum fun k _ => ?_
      dsimp only [d]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _)
    _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt s b d).trans
      (mul_le_mul hb' hd' (Real.sqrt_nonneg _) (embedding3_nonneg _))

theorem le_h3_of_smooth (hα : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f) :
    (wiener α f).toReal ≤ embedding3 α * Real.sqrt (hsEnergy 3 (fourier f)) := by
  rw [← tsum_eq hα hu.le hf]
  exact (summable hα hu.le hf).tsum_le_of_sum_le (sum_le_h3 hα hu (summable_hs hf 3))

theorem h3_divergence (hα : 1 < α) (hu : α < 2)
    (hf : ∀ t ∈ Ico 0 T, SmoothPeriodic (θ t)) (hd : Diverges α θ T) :
    (∫⁻ t in Ico 0 T, ENNReal.ofReal (Real.sqrt (hsEnergy 3 (fourier (θ t))))) = ⊤ := by
  have hle : (∫⁻ t in Ico 0 T, wiener α (θ t)) ≤
      ∫⁻ t in Ico 0 T, ENNReal.ofReal (embedding3 α) *
        ENNReal.ofReal (Real.sqrt (hsEnergy 3 (fourier (θ t)))) := by
    refine setLIntegral_mono' measurableSet_Ico fun t ht => ?_
    rw [← ENNReal.ofReal_mul (embedding3_nonneg _), ← ENNReal.ofReal_toReal (finite hα hu.le (hf t ht))]
    exact ENNReal.ofReal_le_ofReal (le_h3_of_smooth hα hu (hf t ht))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hle
  by_contra h
  exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h) (top_unique (hd.symm.trans_le hle))

/-- The squared-energy rate is bounded by 4³ times the angular Wiener
functional. Consequently the order-three norm has a reciprocal lower
bound at every time of a singular trajectory. -/
theorem h3_rate (hα : 1 < α) (hu : α < 2) {u : Velocity} {t : ℝ}
    (hm : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T)
    (hD : Diverges α θ T) (ht : t ∈ Ico 0 T) :
    1 ≤ 4^3 * embedding3 α / 2 * (T - t) * Real.sqrt (hsEnergy 3 (fourier (θ t))) := by
  have hp := ht.1.trans_lt ht.2
  have hs (b : ℝ) (hb : 0 < b) (hbT : b < T) : Solves α f b θ u :=
    hm.solves b hb (((ENNReal.ofReal_lt_ofReal_iff hp).mpr hbT).trans_eq hT.symm)
  have hr (b : ℝ) (hb : 0 < b) (hbT : b < T) : UniformDecay.Regular b θ := by
    have h := hs b hb hbT
    exact ⟨hb,h.smooth,h.periodic⟩
  have hn (r : ℝ) (_ : r ∈ Ico 0 T) : 0 ≤ hsEnergy 3 (fourier (θ r)) :=
    tsum_nonneg fun k => mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _)
  refine RateLower.scalar (mul_nonneg (by norm_num) (embedding3_nonneg _))
    (fun b hb hbT => (hs b hb hbT).hs_continuous 3) hn ?_ ?_ ht
  · intro r hr'
    obtain ⟨b,hrb,hbT⟩ := exists_between hr'.2
    have h := hs b (hr'.1.trans hrb) hbT
    have hmem : r ∈ Icc 0 b := ⟨hr'.1.le,hrb.le⟩
    refine ⟨_, (h.hs_derivative 3 hmem).hasDerivAt (Icc_mem_nhds hr'.1 hrb),
      ((le_abs_self _).trans (h.hs_rate hα hu.le 3 hmem)).trans
      (mul_le_mul_of_nonneg_right ?_ (hn r ⟨hr'.1.le,hr'.2⟩))⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_h3_of_smooth hα hu (Lifetime.slice h hmem)) (by norm_num)
  · intro r hr' M
    obtain ⟨b,hb,hM⟩ := arbitrarily_large hα hu.le hp hr hD hr'.2 (embedding3 α * M)
    rw [max_eq_right hr'.1] at hb
    have h := hs b (hr'.1.trans_lt hb.1) hb.2
    have hsb := Lifetime.slice h (right_mem_Icc.mpr h.positive.le)
    exact ⟨b,hb,lt_of_mul_lt_mul_left (hM.trans_le (le_h3_of_smooth hα hu hsb))
      (embedding3_nonneg _)⟩

end GsqgSingular.Wiener
