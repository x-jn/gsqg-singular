/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Symbol
public import GsqgSingular.Interaction
public import GsqgSingular.Wiener
public import Mathlib.Tactic.Abel
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

/-!
# Contracted multiplier with a nonconstant weight

A background derivative has frequency u, a weight has frequency q−u,
and the two error frequencies are p and −p−q. The bound separates the
difference of the radial factors from the derivative on the weight.
-/
noncomputable section
namespace GsqgSingular

theorem freq_mul_abs_symbol {α : ℝ} (hα : 1 < α) (p : Mode) :
    freq p * |symbol α p| = freq p ^ (α - 1) := by
  by_cases hp : p = 0
  · simp [hp, Real.zero_rpow (sub_pos.mpr hα).ne']
  rw [symbol_eq_freq α hp, abs_of_pos (Real.rpow_pos_of_pos (freq_pos hp) _),
    show α - 1 = 1 + (α - 2) by ring, Real.rpow_add (freq_pos hp), Real.rpow_one]

/-- Radial part when the lower frequency is on the left. -/
theorem freq_mul_abs_symbol_gap_le {α : ℝ} (hα : 1 < α) (h₂ : α ≤ 2)
    {p r : Mode} (hpr : freq p ≤ freq r) {s : ℝ} (hgap : freq r - freq p ≤ s) :
    freq p * |symbol α p - symbol α r| ≤ (2 - α) * s ^ (α - 1) := by
  have hs : 0 ≤ s := (sub_nonneg.mpr hpr).trans hgap
  by_cases hp : p = 0
  · rw [hp, freq_zero, zero_mul]
    exact mul_nonneg (sub_nonneg.mpr h₂) (Real.rpow_nonneg hs _)
  have hr : r ≠ 0 := by
    intro he
    have hx := (freq_pos hp).trans_le hpr
    rw [he, freq_zero] at hx
    exact (lt_irrefl _) hx
  rw [symbol_eq_freq α hp, symbol_eq_freq α hr,
    abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos
      (freq_pos hp) hpr (sub_nonpos.mpr h₂)))]
  have h := radial_gap_le (sub_nonneg.mpr h₂) (by linarith) (freq_pos hp) hpr hgap
  rwa [show -(2 - α) = α - 2 by ring, show 1 - (2 - α) = α - 1 by ring] at h

namespace WeightedSymbol

/-- Tangential part. The determinant sees only the weight frequency
transverse to u. -/
theorem tangent_le {α : ℝ} (hα : 1 < α) (h₂ : α ≤ 2)
    (q u r : Mode) (hqr : freq q ≤ 2 * freq r) :
    |wedge q u| * |symbol α r| ≤ 2 * freq u * freq (q - u) ^ (α - 1) := by
  have hγ := (sub_pos.mpr hα).le
  have hu := freq_nonneg u
  have hr := freq_nonneg r
  have hwr : |wedge q u| ≤ freq (q - u) * freq u := by
    have hw := wedge_add_left (q - u) u u
    rw [sub_add_cancel, wedge_self, add_zero] at hw
    rw [hw]
    exact abs_wedge_le _ _
  rcases le_total (freq r) (freq (q - u)) with h | h
  · calc
      _ ≤ (2 * freq r * freq u) * |symbol α r| :=
        mul_le_mul_of_nonneg_right
          ((abs_wedge_le q u).trans (mul_le_mul_of_nonneg_right hqr hu)) (abs_nonneg _)
      _ = 2 * freq u * (freq r * |symbol α r|) := by ring
      _ ≤ _ := by
        rw [freq_mul_abs_symbol hα]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr h hγ) (by positivity)
  have hh := freq_nonneg (q - u)
  have hm : freq (q - u) * |symbol α r| ≤ freq (q - u) ^ (α - 1) := by
    by_cases hx : q - u = 0
    · rw [hx, freq_zero, zero_mul]
      exact Real.rpow_nonneg le_rfl _
    have hx' := freq_pos hx
    have hr' : r ≠ 0 := by
      intro he
      have ht := hx'.trans_le h
      rw [he, freq_zero] at ht
      exact (lt_irrefl _) ht
    rw [← freq_mul_abs_symbol hα, symbol_eq_freq α hr', symbol_eq_freq α hx,
      abs_of_pos (Real.rpow_pos_of_pos (freq_pos hr') _),
      abs_of_pos (Real.rpow_pos_of_pos hx' _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx' h (sub_nonpos.mpr h₂)) hh
  calc
    _ ≤ (freq (q - u) * freq u) * |symbol α r| :=
      mul_le_mul_of_nonneg_right hwr (abs_nonneg _)
    _ = freq u * (freq (q - u) * |symbol α r|) := by ring
    _ ≤ freq u * freq (q - u) ^ (α - 1) := mul_le_mul_of_nonneg_left hm hu
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hu]) (Real.rpow_nonneg hh _)

theorem ordered_le {α : ℝ} (hα : 1 < α) (h₂ : α ≤ 2) (p r q u : Mode)
    (hpr : freq p ≤ freq r) (hgap : freq r - freq p ≤ freq q)
    (hqr : freq q ≤ freq p + freq r) (hdet : |wedge p u - wedge r u| = |wedge q u|) :
    |wedge p u * symbol α p - wedge r u * symbol α r| ≤
      (2 - α) * freq u * freq q ^ (α - 1) + 2 * freq u * freq (q - u) ^ (α - 1) := by
  rw [show wedge p u * symbol α p - wedge r u * symbol α r =
    wedge p u * (symbol α p - symbol α r) + (wedge p u - wedge r u) * symbol α r by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    calc
      _ ≤ (freq p * freq u) * |symbol α p - symbol α r| :=
        mul_le_mul_of_nonneg_right (abs_wedge_le _ _) (abs_nonneg _)
      _ = freq u * (freq p * |symbol α p - symbol α r|) := by ring
      _ ≤ freq u * ((2 - α) * freq q ^ (α - 1)) :=
        mul_le_mul_of_nonneg_left (freq_mul_abs_symbol_gap_le hα h₂ hpr hgap) (freq_nonneg _)
      _ = _ := by ring
  · rw [abs_mul, hdet]
    exact tangent_le hα h₂ q u r (by linarith only [hpr, hqr])

end WeightedSymbol

/-- Full pairing for a background gradient of frequency u times a weight of
frequency q−u. The second term is zero for a constant weight. -/
theorem abs_weighted_drift_le {α : ℝ} (hα : 1 < α) (h₂ : α ≤ 2) (p q u : Mode) :
    |wedge p u * symbol α p - wedge (p + q) u * symbol α (p + q)| ≤
      (2 - α) * freq u * freq q ^ (α - 1) + 2 * freq u * freq (q - u) ^ (α - 1) := by
  have hdet : |wedge (p + q) u - wedge p u| = |wedge q u| := by
    rw [wedge_add_left, add_sub_cancel_left]
  have hq := freq_add_le (-p) (p + q)
  rw [neg_add_cancel_left, freq_neg] at hq
  rcases le_total (freq p) (freq (p + q)) with h | h
  · apply WeightedSymbol.ordered_le hα h₂ _ _ _ _ h _ hq
    · rwa [abs_sub_comm]
    · linarith only [freq_add_le p q]
  · rw [abs_sub_comm]
    have hp := freq_add_le (p + q) (-q)
    rw [add_neg_cancel_right, freq_neg] at hp
    exact WeightedSymbol.ordered_le hα h₂ _ _ _ _ h (by linarith only [hp])
      (by linarith only [hq]) hdet

private theorem abs_component_ordered {α : ℝ} (hα : 1 < α) (h₂ : α ≤ 2)
    (d : Mode → ℝ) (hd : ∀ p, |d p| ≤ freq p) (p k : Mode) (hpk : freq p ≤ freq k)
    {s : ℝ} (hgap : freq k - freq p ≤ s) (hsub : |d p - d k| ≤ s) :
    |d p * symbol α p - d k * symbol α k| ≤ 2 * s ^ (α - 1) := by
  have hγ := (sub_pos.mpr hα).le
  have hs := (abs_nonneg _).trans hsub
  rw [two_mul]
  rcases le_or_gt (freq k) s with h | h
  · have aux (r : Mode) (hr : freq r ≤ s) :
        |d r * symbol α r| ≤ s ^ (α - 1) := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right (hd r) (abs_nonneg _)).trans ?_
      rw [freq_mul_abs_symbol hα]
      exact Real.rpow_le_rpow (freq_nonneg _) hr hγ
    exact (abs_sub _ _).trans (add_le_add (aux _ (hpk.trans h)) (aux _ h))
  rw [show d p * symbol α p - d k * symbol α k =
    d p * (symbol α p - symbol α k) + (d p - d k) * symbol α k by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hd p) (abs_nonneg _)).trans
      ((freq_mul_abs_symbol_gap_le hα h₂ hpk hgap).trans
        (mul_le_of_le_one_left (Real.rpow_nonneg hs _) (by linarith only [hα])))
  · rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hsub (abs_nonneg _)).trans ?_
    rcases hs.eq_or_lt with he | hs'
    · rw [← he, zero_mul]; exact Real.rpow_nonneg le_rfl _
    have hk : k ≠ 0 := by
      intro he
      rw [he, freq_zero] at h
      exact (not_lt_of_ge hs) h
    rw [symbol_eq_freq α hk, abs_of_pos (Real.rpow_pos_of_pos (freq_pos hk) _)]
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hs' h.le (sub_nonpos.mpr h₂)) hs).trans ?_
    rw [show α - 1 = 1 + (α - 2) by ring, Real.rpow_add hs', Real.rpow_one]

/-- Hölder estimate for a component of the velocity symbol. -/
theorem abs_component_gap_le {α : ℝ} (hα : 1 < α) (h₂ : α ≤ 2)
    (d : Mode → ℝ) (hd : ∀ p, |d p| ≤ freq p)
    (hsub : ∀ p k, |d p - d k| ≤ freq (k - p)) (p k : Mode) :
    |d p * symbol α p - d k * symbol α k| ≤ 2 * freq (k - p) ^ (α - 1) := by
  rcases le_total (freq p) (freq k) with h | h
  · have hk := freq_add_le (k - p) p
    rw [sub_add_cancel] at hk
    exact abs_component_ordered hα h₂ d hd p k h (by linarith only [hk]) (hsub p k)
  · have hp := freq_add_le (p - k) k
    rw [sub_add_cancel] at hp
    rw [abs_sub_comm, ← freq_neg (k - p), neg_sub]
    exact abs_component_ordered hα h₂ d hd k p h (by linarith only [hp]) (hsub k p)

theorem abs_north_gap_le {α : ℝ} (hα : 1 < α) (h₂ : α ≤ 2) (p k : Mode) :
    |Synthesis.north p * symbol α p - Synthesis.north k * symbol α k| ≤
      2 * freq (k - p) ^ (α - 1) := by
  refine abs_component_gap_le hα h₂ Synthesis.north abs_fst_le_freq ?_ p k
  intro x y
  rw [abs_sub_comm]
  simpa only [Synthesis.north, Prod.fst_sub, Int.cast_sub] using abs_fst_le_freq (y - x)

theorem abs_west_gap_le {α : ℝ} (hα : 1 < α) (h₂ : α ≤ 2) (p k : Mode) :
    |Synthesis.west p * symbol α p - Synthesis.west k * symbol α k| ≤
      2 * freq (k - p) ^ (α - 1) := by
  refine abs_component_gap_le hα h₂ Synthesis.west ?_ ?_ p k
  · intro x
    simpa only [Synthesis.west, abs_neg] using abs_snd_le_freq x
  · intro x y
    simp only [Synthesis.west, neg_sub_neg]
    simpa only [Prod.snd_sub, Int.cast_sub] using abs_snd_le_freq (y - x)

/-- Separate the fractional weight derivative from the background seminorm. -/
theorem abs_weighted_drift_split {α : ℝ} (hα : 1 < α) (h₂ : α ≤ 2) (p u v : Mode) :
    |wedge p u * symbol α p - wedge (p + (u + v)) u * symbol α (p + (u + v))| ≤
      (2 - α) * freq u ^ α + (4 - α) * freq u * freq v ^ (α - 1) := by
  have h := abs_weighted_drift_le hα h₂ p (u + v) u
  rw [add_sub_cancel_left] at h
  have hγ := (sub_pos.mpr hα).le
  have hq := (Real.rpow_le_rpow (freq_nonneg _) (freq_add_le u v) hγ).trans
    (Real.rpow_add_le_add_rpow (freq_nonneg _) (freq_nonneg _) hγ (by linarith only [h₂]))
  have he : freq u * freq u ^ (α - 1) = freq u ^ α := by
    by_cases hu : u = 0
    · simp [hu, Real.zero_rpow (zero_lt_one.trans hα).ne']
    have hy := Real.rpow_add (freq_pos hu) 1 (α - 1)
    rw [Real.rpow_one, show 1 + (α - 1) = α by ring] at hy
    exact hy.symm
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hq
    (mul_nonneg (sub_nonneg.mpr h₂) (freq_nonneg _))) le_rfl).trans ?_)
  rw [← he]
  exact le_of_eq (by ring)

end GsqgSingular

/-!
# Quadratic error in a spatially weighted periodic drift

The symmetrized estimate costs one fractional derivative on the weight
and no derivative on the error. Only the background seminorm of order α
occurs with an undifferentiated weight, and its coefficient vanishes at
the stationary endpoint. Absolute convergence precedes every reindexing.
-/

open MeasureTheory
open scoped ContDiff Real
namespace GsqgSingular.WeightedPairing

variable {α : ℝ} {e W w : Field} {V : Point → Point}

/-- The full Wiener mass of a multiplier, retaining the constant term. -/
def mass (w : Field) : ℝ := ∑' v, ‖fourier w v‖

theorem moment {β : ℝ} (hb : 0 < β) (hu : β ≤ 2) (he : SmoothPeriodic e) :
    HasSum (fun k => freq k ^ β * ‖fourier e k‖) (wiener β e).toReal := by
  have hn (k : Mode) := mul_nonneg (Wiener.power_nonneg β k) (norm_nonneg (fourier e k))
  have hs : Summable (fun k => freq k ^ β * ‖fourier e k‖) := by
    refine (Wiener.summable (by norm_num : (1 : ℝ) < 2) le_rfl he).of_nonneg_of_le hn ?_
    intro k
    by_cases hk : k = 0
    · simp [hk, Real.zero_rpow hb.ne']
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_freq hk) hu)
      (norm_nonneg _)
  have heq : wiener β e = ENNReal.ofReal (∑' k, freq k ^ β * ‖fourier e k‖) := by
    rw [wiener, ENNReal.ofReal_tsum_of_nonneg hn hs]
    refine tsum_congr fun k => ?_
    by_cases hk : k = 0
    · simp [hk, Real.zero_rpow hb.ne']
    rw [ite_eq_right hk, freq_rpow]
  rw [heq, ENNReal.toReal_ofReal (tsum_nonneg hn)]
  exact hs.hasSum

/-- Fourier expansion of w e (−D e · ∇W), indexed by the first error mode,
the weight mode, and the other error mode, respectively. -/
def term (α : ℝ) (a b c : Mode → ℂ) (x : Mode × Mode × Mode) : ℂ :=
  a x.1 * (c x.2.1 * rhsTerm α a b x.2.2 (-x.1 - x.2.1 - x.2.2))

private theorem rhs_bound (hα : 1 < α) (a b : Mode → ℂ) (p u : Mode) :
    ‖rhsTerm α a b p u‖ ≤
      (freq p ^ (α - 1) * ‖a p‖) * (freq u * ‖b u‖) := by
  simp only [rhsTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_wedge_le p u) (abs_nonneg _))
      (norm_nonneg _)) (norm_nonneg _)).trans ?_
  rw [← freq_mul_abs_symbol hα]
  exact le_of_eq (by ring)

theorem summable (hα : 1 < α) (hu : α ≤ 2) (he : SmoothPeriodic e)
    (hW : SmoothPeriodic W) (hw : SmoothPeriodic w) :
    Summable (term α (fourier e) (fourier W) (fourier w)) := by
  have hγ := sub_pos.mpr hα
  have hev := (moment hγ (by linarith only [hu]) he).summable
  have hn (p : Mode) := mul_nonneg (Wiener.power_nonneg (α - 1) p) (norm_nonneg (fourier e p))
  have hvp := (Synthesis.moments hw).summable.mul_of_nonneg hev (fun _ => norm_nonneg _) hn
  have hkvp := (Synthesis.moments he).summable.mul_of_nonneg hvp (fun _ => norm_nonneg _)
    (fun x => mul_nonneg (norm_nonneg _) (hn x.2))
  have hB := moment (β := 1) zero_lt_one one_le_two hW
  have hsup (u : Mode) : freq u * ‖fourier W u‖ ≤ (wiener 1 W).toReal := by
    have H := hB.summable.le_tsum u
      (fun r _ => mul_nonneg (Wiener.power_nonneg _ _) (norm_nonneg _))
    rwa [Real.rpow_one, hB.tsum_eq] at H
  refine (hkvp.mul_right (wiener 1 W).toReal).of_norm_bounded ?_
  rintro ⟨k,v,p⟩
  simp only [term, norm_mul]
  calc
    _ ≤ ‖fourier e k‖ * (‖fourier w v‖ * ((freq p ^ (α - 1) * ‖fourier e p‖) *
        (wiener 1 W).toReal)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (rhs_bound hα _ _ _ _).trans (mul_le_mul_of_nonneg_left (hsup _) (hn p))
    _ = _ := by ring

private theorem join {ι κ : Type*} {f : ι × κ → ℂ} {g : ι → ℂ} {z : ℂ}
    (h : Summable f) (hg : HasSum g z) (hf : ∀ i, HasSum (fun j => f (i,j)) (g i)) :
    HasSum f z := by
  have h' := h.hasSum.prod_fiberwise hf
  exact (h'.unique hg) ▸ h.hasSum

theorem physical (hα : 1 < α) (hu : α ≤ 2) (he : SmoothPeriodic e)
    (hW : SmoothPeriodic W) (hw : SmoothPeriodic w) (hv : ContDiff ℝ ∞ V)
    (hp : Periodic V) (hl : VelocityLaw α e V) :
    HasSum (term α (fourier e) (fourier W) (fourier w))
      (mean (fun x => e x * (w x * -(fderiv ℝ W x (V x)))) : ℂ) := by
  let T : Field := fun x => -(fderiv ℝ W x (V x))
  have hc : Continuous T := ((hW.1.continuous_fderiv (by simp)).clm_apply hv.continuous).neg
  have h₀ := Interaction.product_hasSum he (hw.1.continuous.mul hc) 0
  simp only [FourierUnique.fourier_zero, zero_sub] at h₀
  have hs := summable hα hu he hW hw
  refine join hs h₀ ?_
  intro k
  have hk : Summable (fun y : Mode × Mode =>
      term α (fourier e) (fourier W) (fourier w) (k, y)) :=
    hs.comp_injective (i := fun y : Mode × Mode => (k,y)) (fun _ _ h => congrArg Prod.snd h)
  refine join hk ((Interaction.product_hasSum hw hc (-k)).mul_left (fourier e k)) ?_
  intro v
  exact ((Interaction.transport_hasSum hW hv hp hl (-k-v)).mul_left (fourier w v)).mul_left
    (fourier e k)

private def swap : Equiv (Mode × Mode × Mode) (Mode × Mode × Mode) where
  toFun x := (x.2.2, x.2.1, x.1)
  invFun x := (x.2.2, x.2.1, x.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The transfer factor associated to the two independent coefficients. -/
def cost (α : ℝ) (b c : Mode → ℂ) (v u : Mode) : ℝ :=
  (2 - α) * (‖c v‖ * (freq u ^ α * ‖b u‖)) +
  (4 - α) * ((freq v ^ (α - 1) * ‖c v‖) * (freq u * ‖b u‖))

theorem cost_nonneg (hu : α ≤ 2) (b c : Mode → ℂ) (v u : Mode) :
    0 ≤ cost α b c v u := by
  have h₁ := sub_nonneg.mpr hu
  have h₂ : 0 ≤ 4 - α := by linarith
  have h₃ := freq_nonneg u
  have h₄ := freq_nonneg v
  unfold cost
  positivity

private theorem cost_sum {a b c d : ℝ} {B C : Mode → ℂ}
    (hB : HasSum (fun u => freq u ^ α * ‖B u‖) a)
    (hB' : HasSum (fun u => freq u * ‖B u‖) b)
    (hC : HasSum (fun v => ‖C v‖) c)
    (hC' : HasSum (fun v => freq v ^ (α - 1) * ‖C v‖) d) :
    HasSum (fun x : Mode × Mode => cost α B C x.1 x.2)
      ((2 - α) * (c * a) + (4 - α) * (d * b)) := by
  have h := hC.mul hB (hC.summable.mul_of_nonneg hB.summable (fun _ => norm_nonneg _)
    (fun _ => mul_nonneg (Wiener.power_nonneg _ _) (norm_nonneg _)))
  have h' := hC'.mul hB' (hC'.summable.mul_of_nonneg hB'.summable
    (fun _ => mul_nonneg (Wiener.power_nonneg _ _) (norm_nonneg _))
    (fun _ => mul_nonneg (freq_nonneg _) (norm_nonneg _)))
  exact (h.mul_left (2 - α)).add (h'.mul_left (4 - α))

private theorem majorant {A B : ℝ} {a b c : Mode → ℂ} (hu : α ≤ 2)
    (ha : HasSum (fun k => ‖a k‖^2) A)
    (hb : HasSum (fun x : Mode × Mode => cost α b c x.1 x.2) B) :
    HasSum (fun x : Mode × Mode × Mode =>
      cost α b c x.2.1 (-x.1 - x.2.1 - x.2.2) * ((‖a x.1‖^2 + ‖a x.2.2‖^2) / 2)) (B * A) := by
  have htotal := ha.mul hb (ha.summable.mul_of_nonneg hb.summable (fun _ => sq_nonneg _)
    (fun _ => cost_nonneg hu _ _ _ _))
  let e := Equiv.prodCongrRight (fun k : Mode =>
    Equiv.prodCongrRight (fun v : Mode => Equiv.subLeft (-k - v)))
  have h : HasSum (fun x : Mode × Mode × Mode =>
      ‖a x.1‖^2 * cost α b c x.2.1 (-x.1 - x.2.1 - x.2.2)) (A * B) :=
    e.hasSum_iff.mpr htotal
  have h' := (h.add (swap.hasSum_iff.mpr h)).div_const 2
  rw [show (A * B + A * B) / 2 = B * A by ring] at h'
  refine h'.congr_fun ?_
  rintro ⟨k,v,p⟩
  change cost α b c v (-k-v-p) * ((‖a k‖^2 + ‖a p‖^2) / 2) =
    (‖a k‖^2 * cost α b c v (-k-v-p) + ‖a p‖^2 * cost α b c v (-p-v-k)) / 2
  rw [show -p-v-k = -k-v-p by abel]
  ring

theorem paired_term (hα : 1 < α) (hu : α ≤ 2) (a b c : Mode → ℂ) (k v p : Mode) :
    ‖term α a b c (k,v,p) + term α a b c (p,v,k)‖ ≤
      cost α b c v (-k - v - p) * ((‖a k‖^2 + ‖a p‖^2) / 2) := by
  let u := -k - v - p
  let m := wedge p u * symbol α p + wedge k u * symbol α k
  have h : term α a b c (k,v,p) + term α a b c (p,v,k) =
      (m : ℂ) * a k * a p * b u * c v := by
    simp only [term, rhsTerm, m, u, show -p - v - k = -k - v - p by abel]
    push_cast
    ring
  have hm : |m| ≤ (2 - α) * freq u ^ α + (4 - α) * freq u * freq v ^ (α - 1) := by
    have hb := abs_weighted_drift_split hα hu p u v
    have hx : p + (u + v) = -k := by unfold u; abel
    have hn : wedge (-k) u = -wedge k u := by
      simp only [wedge, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
      ring
    rw [hx, hn, Constant.symbol_neg, neg_mul, sub_neg_eq_add] at hb
    exact hb
  rw [h]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ((2 - α) * freq u ^ α + (4 - α) * freq u * freq v ^ (α - 1)) *
        ‖a k‖ * ‖a p‖ * ‖b u‖ * ‖c v‖ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
          (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
    _ = cost α b c v u * (‖a k‖ * ‖a p‖) := by unfold cost; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (cost_nonneg hu _ _ _ _)
      nlinarith only [sq_nonneg (‖a k‖ - ‖a p‖)]

/-- The norm uses unnormalized area. The price of a nonconstant weight is
its order α−1 Fourier seminorm times the order one background seminorm.
The estimate is uniform across all error frequencies. -/
theorem weighted_drift_estimate (hα : 1 < α) (hu : α ≤ 2) (he : SmoothPeriodic e)
    (hW : SmoothPeriodic W) (hw : SmoothPeriodic w) (hv : ContDiff ℝ ∞ V)
    (hp : Periodic V) (hl : VelocityLaw α e V) :
    |∫ x in cell, 2 * e x * (w x * -(fderiv ℝ W x (V x)))| ≤
      ((2 - α) * (mass w * (wiener α W).toReal) +
        (4 - α) * ((wiener (α - 1) w).toReal * (wiener 1 W).toReal)) *
        ∫ x in cell, e x ^ 2 := by
  have hb := moment (β := 1) zero_lt_one one_le_two hW
  simp only [Real.rpow_one] at hb
  have hc : HasSum (fun v => ‖fourier w v‖) (mass w) := (Synthesis.moments hw).summable.hasSum
  have hcost := cost_sum (Wiener.hasSum hα hu hW) hb hc
    (moment (sub_pos.mpr hα) (by linarith only [hu]) hw)
  have hm := majorant hu (Parseval.parseval he.1.continuous) hcost
  have h := physical hα hu he hW hw hv hp hl
  have H := (h.add (swap.hasSum_iff.mpr h)).norm_le_of_bounded hm
    (fun x => paired_term hα hu _ _ _ x.1 x.2.1 x.2.2)
  let c := ((2 * π) ^ 2)⁻¹
  have hc' : 0 < c := by unfold c; positivity
  rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, ← two_mul] at H
  simp only [mean] at H
  simp_rw [mul_assoc (2 : ℝ) (e _)]
  rw [integral_const_mul]
  apply le_of_mul_le_mul_left _ hc'
  rw [show ∀ u : ℝ, c * |u| = |c * u| from fun u => by rw [abs_mul, abs_of_pos hc']]
  convert H using 1
  · congr 1
    unfold c
    ring
  · unfold c
    ring

/-! ## Sharpness of the weight derivative

Take e = cos(n x), W = cos y, and w = 2 + cos(2n x + y). The active
velocity of e is vertical. Multiplication by w selects one of the modes
of the unweighted quadratic density. Both the full Fourier mass of w
and the scalar energy of e are fixed as n varies.
-/

open Constant

private theorem shear_symbol (α : ℝ) (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * symbol α (n,0) = (n : ℝ) ^ (α - 1) := by
  have h : ((n, 0) : Mode) ≠ 0 := by simp [Prod.ext_iff, hn.ne']
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : freq (n, 0) = (n : ℝ) := by simp [freq, Real.sqrt_sq hn'.le]
  rw [symbol_eq_freq α h, hf, show α - 1 = 1 + (α - 2) by ring, Real.rpow_add hn',
    Real.rpow_one]

private theorem single_mode_pair (α : ℝ) (n : ℕ) (hn : 0 < n) (x : Point) :
    2 * wave (n,0) x * -(fderiv ℝ (wave (0,1)) x (flow α (n,0) x)) =
      (n : ℝ) ^ (α - 1) * ((wave (2*n,1) x - wave (2*n,-1) x) / 2) := by
  rw [show wave (0,1) = (fun y => Real.cos (angle (0,1) y)) from rfl,
    ((angle (0,1)).hasFDerivAt.cos).fderiv]
  change 2 * wave (n,0) x * -(-Real.sin (angle (0,1) x) *
    angle (0,1) (flow α (n,0) x)) = _
  have hv : angle (0,1) (flow α (n,0) x) =
      -((n : ℝ) ^ (α - 1)) * Real.sin ((n : ℝ) * x.1) := by
    simp [angle_apply, flow, sine, ← shear_symbol α n hn]
  have ha : angle (2*n,1) x = 2 * ((n : ℝ) * x.1) + x.2 := by norm_num [angle_apply]; ring
  have hb : angle (2*n,-1) x = 2 * ((n : ℝ) * x.1) - x.2 := by norm_num [angle_apply]; ring
  rw [hv]
  simp only [wave, ha, hb, Real.cos_add, Real.cos_sub, Real.sin_two_mul]
  simp [angle_apply]
  ring

private theorem pair_trig (a b : ℝ) :
    (2 + Real.cos a) * ((Real.cos a - Real.cos b) / 2) =
      Real.cos a - Real.cos b +
        (1 / 4) * (1 + Real.cos (2 * a) - Real.cos (a + b) - Real.cos (a - b)) := by
  rw [Real.cos_two_mul, Real.cos_add, Real.cos_sub]
  ring

private theorem pair_expansion (α : ℝ) (n : ℕ) (hn : 0 < n) (x : Point) :
    2 * wave (n,0) x * ((2 + wave (2*n,1) x) *
      -(fderiv ℝ (wave (0,1)) x (flow α (n,0) x))) =
      (n : ℝ) ^ (α - 1) * (wave (2*n,1) x - wave (2*n,-1) x +
        (1 / 4) * (wave 0 x + wave (4*n,2) x - wave (4*n,0) x - wave (0,2) x)) := by
  rw [mul_left_comm, single_mode_pair α n hn, mul_left_comm]
  have h := pair_trig (angle (2*n,1) x) (angle (2*n,-1) x)
  have h₁ : 2 * angle (2*n,1) x = angle (4*n,2) x := by norm_num [angle_apply]; ring
  have h₂ : angle (2*n,1) x + angle (2*n,-1) x = angle (4*n,0) x := by
    norm_num [angle_apply]; ring
  have h₃ : angle (2*n,1) x - angle (2*n,-1) x = angle (0,2) x := by
    norm_num [angle_apply]; ring
  have h₀ : wave 0 x = 1 := by simp [wave, angle_apply]
  rw [h₁,h₂,h₃] at h
  rw [h₀]
  exact congrArg (((n : ℝ) ^ (α - 1)) * ·) h

/-- A background of unit frequency and a smooth weight between one and three
produce the full order α−1 on the left. At α=2 the same weighted pairing
stays nonzero, even though the unweighted form vanishes. -/
theorem weighted_mode_identity (α : ℝ) (n : ℕ) (hn : 0 < n) :
    mean (fun x => 2 * wave (n,0) x * ((2 + wave (2*n,1) x) *
      -(fderiv ℝ (wave (0,1)) x (flow α (n,0) x)))) = (n : ℝ) ^ (α - 1) / 4 := by
  simp_rw [pair_expansion α n hn]
  have hc (k : Mode) := (smooth_wave k).continuous
  have hcont := ((hc 0).add (hc (4*n,2))).sub (hc (4*n,0))
  apply Complex.ofReal_injective
  rw [← FourierUnique.fourier_zero, fourier_scale,
    FourierDeriv.fourier_add
      (f := fun x => wave (2*n,1) x - wave (2*n,-1) x)
      (g := fun x => 1/4 * (wave 0 x + wave (4*n,2) x - wave (4*n,0) x - wave (0,2) x))
      ((hc (2*n,1)).sub (hc (2*n,-1)))
      ((continuous_const (y := (1/4:ℝ))).mul (hcont.sub (hc (0,2)))),
    Parseval.fourier_sub (hc (2*n,1)) (hc (2*n,-1)), fourier_scale,
    Parseval.fourier_sub (f := fun x => wave 0 x + wave (4*n,2) x - wave (4*n,0) x) hcont (hc (0,2)),
    Parseval.fourier_sub (f := fun x => wave 0 x + wave (4*n,2) x) ((hc 0).add (hc (4*n,2))) (hc (4*n,0)),
    FourierDeriv.fourier_add (hc 0) (hc (4*n,2))]
  have h4 : (0 : ℤ) ≠ 4 * n := by omega
  have hm4 : (0 : ℤ) ≠ -(4 * n) := by omega
  norm_num [fourier_wave, Prod.ext_iff, hn.ne', h4, hm4]
  ring

theorem test_weight_properties (n : ℕ) :
    SmoothPeriodic (fun x => 2 + wave (2*n,1) x) ∧
    ∀ x, 1 ≤ 2 + wave (2*n,1) x ∧ 2 + wave (2*n,1) x ≤ 3 := by
  refine ⟨⟨contDiff_const.add (smooth_wave _), fun x k => by simp only [periodic_wave _ x k]⟩, ?_⟩
  intro x
  unfold wave
  constructor <;> linarith [Real.neg_one_le_cos (angle (2*n,1) x), Real.cos_le_one (angle (2*n,1) x)]

/-- Fourier seminorm of the same weights, with the zero mode omitted. -/
theorem test_weight_moment (β : ℝ) (n : ℕ) :
    (wiener β (fun x => 2 + wave (2*n,1) x)).toReal = freq (2*n,1) ^ β := by
  let p : Mode := (2*n,1)
  have hp : p ≠ 0 := by simp [p, Prod.ext_iff]
  have hp' : -p ≠ 0 := neg_ne_zero.mpr hp
  have hne : p ≠ -p := by norm_num [p, Prod.ext_iff]
  have hh {k : Mode} (hk : k ≠ 0) :
      fourier (fun x => 2 + wave p x) k = fourier (wave p) k := by
    simpa only [sub_neg_eq_add, add_comm (2 : ℝ)] using
      Shift.fourier_sub_const (smooth_wave p).continuous (-2) hk
  change (wiener β (fun x => 2 + wave p x)).toReal = freq p ^ β
  rw [wiener, tsum_eq_add_tsum_ite p, tsum_eq_single (-p)]
  · rw [ite_eq_right hp, ite_eq_right hne.symm, ite_eq_right hp', hh hp, hh hp',
      fourier_wave, fourier_wave, ← freq_rpow, ← freq_rpow, freq_neg]
    have hf := Wiener.power_nonneg β p
    simp only [ite_true, ite_eq_right hne, ite_eq_right hne.symm, add_zero, zero_add]
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)]
    norm_num
    ring
  · intro k hk
    by_cases hkp : k = p
    · simp [hkp]
    by_cases hk₀ : k = 0
    · simp [hk₀, hp.symm]
    simp [hkp, hk, hk₀, hh hk₀, fourier_wave]

private theorem large_scale {γ β C : ℝ} (hb : 0 ≤ β) (hgap : β < γ) (hC : 0 ≤ C) :
    ∃ n : ℕ, 0 < n ∧ C * (1 + freq (2*n,1) ^ β) < (n : ℝ) ^ γ / 4 := by
  let K := 4 * C * (1 + 3 ^ β)
  have hK : 0 ≤ K := by unfold K; positivity
  have hd := sub_pos.mpr hgap
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (K ^ (γ - β)⁻¹))
  have hn1 := (le_max_left _ _).trans hn.le
  have hn0 := zero_lt_one.trans_le hn1
  have ha := Real.rpow_lt_rpow (Real.rpow_nonneg hK _) ((le_max_right _ _).trans_lt hn) hd
  rw [← Real.rpow_mul hK, inv_mul_cancel₀ hd.ne', Real.rpow_one] at ha
  have hf : freq (2*n,1) ≤ 3 * (n : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [freq_sq]
    norm_num
    nlinarith
  refine ⟨n, by exact_mod_cast hn0, ?_⟩
  have h := Real.rpow_le_rpow (freq_nonneg _) hf hb
  rw [Real.mul_rpow (by norm_num) hn0.le] at h
  calc
    _ ≤ C * ((n : ℝ)^β + 3 ^ β * (n : ℝ)^β) :=
      mul_le_mul_of_nonneg_left (add_le_add (Real.one_le_rpow hn1 hb) h) hC
    _ = K * (n : ℝ)^β / 4 := by unfold K; ring
    _ < (n : ℝ) ^ (γ - β) * (n : ℝ)^β / 4 :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right ha (Real.rpow_pos_of_pos hn0 _))
        (by norm_num)
    _ = _ := by rw [← Real.rpow_add hn0, sub_add_cancel]

/-- With bounded scalar amplitude and a fixed smooth background, every
order β below α−1 fails for the weight, even for weights in [1,3]. -/
theorem no_lower_order {α β C : ℝ} (hb : 0 ≤ β) (hlt : β < α - 1) (hC : 0 ≤ C) :
    ∃ n : ℕ, 0 < n ∧ C * (1 + (wiener β (fun x => 2 + wave (2*n,1) x)).toReal) <
      mean (fun x => 2 * wave (n,0) x * ((2 + wave (2*n,1) x) *
        -(fderiv ℝ (wave (0,1)) x (flow α (n,0) x)))) := by
  obtain ⟨n,hn,h⟩ := large_scale hb hlt hC
  refine ⟨n,hn,?_⟩
  rwa [weighted_mode_identity α n hn, test_weight_moment]

theorem test_weight_mass (n : ℕ) : mass (fun x => 2 + wave (2*n,1) x) = 3 := by
  let w : Field := fun x => 2 + wave (2*n,1) x
  have hf : fourier w 0 = 2 := by
    have h : w = fun x => 2 * wave 0 x + wave (2*n,1) x := by
      funext x
      simp [w, wave, angle_apply]
    rw [h, FourierDeriv.fourier_add (f := fun x => 2 * wave 0 x)
      ((continuous_const (y := (2:ℝ))).mul (smooth_wave 0).continuous)
      (smooth_wave (2*n,1)).continuous, fourier_scale]
    norm_num [fourier_wave, Prod.ext_iff]
  have hm : Summable (fun k => ‖fourier w k‖) :=
    (Synthesis.moments (test_weight_properties n).1).summable
  let g := fun k : Mode => if k = 0 then (0:ℝ) else ‖fourier w k‖
  have hg (k) : 0 ≤ g k := by unfold g; split <;> simp
  have hs : Summable g := hm.of_nonneg_of_le hg (by intro k; unfold g; split <;> simp)
  have h : (∑' k, g k) = 1 := by
    have hw : wiener 0 w = ENNReal.ofReal (∑' k, g k) := by
      rw [wiener, ENNReal.ofReal_tsum_of_nonneg hg hs]
      simp [g]
    have h₀ : (wiener 0 w).toReal = 1 := by
      simpa only [w, Real.rpow_zero] using test_weight_moment 0 n
    rwa [hw, ENNReal.toReal_ofReal (tsum_nonneg hg)] at h₀
  change (∑' k, ‖fourier w k‖) = 3
  rw [hm.tsum_eq_add_tsum_ite 0, hf]
  unfold g at h
  rw [h]
  norm_num

theorem test_wave_energy {n : ℕ} (hn : 0 < n) :
    mean (fun x => wave (n,0) x ^ 2) = 1 / 2 := by
  have he (x : Point) : wave (n,0) x ^ 2 = (1/2) * (wave 0 x + wave (2*n,0) x) := by
    have h : angle (2*n,0) x = 2 * angle (n,0) x := by norm_num [angle_apply]; ring
    have h₀ : angle 0 x = 0 := by simp [angle_apply]
    rw [wave, wave, wave, h₀, Real.cos_zero, h, Real.cos_two_mul]
    ring
  simp_rw [he]
  apply Complex.ofReal_injective
  rw [← FourierUnique.fourier_zero, fourier_scale,
    FourierDeriv.fourier_add (smooth_wave 0).continuous (smooth_wave (2*n,0)).continuous]
  have h2 : (0 : ℤ) ≠ 2 * n := by omega
  have hm2 : (0 : ℤ) ≠ -(2 * n) := by omega
  norm_num [fourier_wave, Prod.ext_iff, hn.ne', h2, hm2]

/-- Sharpness for weights in a fixed positive range and a fixed unit wave
as background. All scalars e in this test are stationary solutions. -/
theorem sharp_weight_order {α β C : ℝ} (hb : 0 ≤ β) (hlt : β < α - 1) (hC : 0 ≤ C) :
    ∃ (e w : Field) (V : Point → Point), SmoothPeriodic e ∧ mean e = 0 ∧
      (∀ x, |e x| ≤ 1) ∧ mean (fun x => e x ^ 2) = 1 / 2 ∧
      (∀ S : ℝ, 0 < S → Solves α e S (fun _ => e) (fun _ => V)) ∧
      SmoothPeriodic w ∧ (∀ x, 1 ≤ w x ∧ w x ≤ 3) ∧ mass w = 3 ∧
      C * (mass w + (wiener β w).toReal) * mean (fun x => e x ^ 2) <
        |mean (fun x => 2 * e x * (w x * -(fderiv ℝ (wave (0,1)) x (V x))))| := by
  obtain ⟨n,hn,h⟩ := no_lower_order hb hlt (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) hC)
  obtain ⟨hw,hr⟩ := test_weight_properties n
  refine ⟨wave (n,0), fun x => 2 + wave (2*n,1) x, flow α (n,0),
    ⟨smooth_wave _, periodic_wave _⟩, ?_, fun x => Real.abs_cos_le_one _,
    test_wave_energy hn, fun S hs => solves_wave _ _ _ hs, hw, hr, test_weight_mass n, ?_⟩
  · apply Complex.ofReal_injective
    rw [← FourierUnique.fourier_zero, fourier_wave]
    have h₀ : (0 : ℤ) ≠ n := by omega
    have h₁ : (0 : ℤ) ≠ -(n : ℤ) := by omega
    simp [Prod.ext_iff, h₀, h₁]
  · rw [test_wave_energy hn, test_weight_mass]
    apply lt_of_le_of_lt _ (h.trans_le (le_abs_self _))
    have he : 0 ≤ (wiener β (fun x => 2 + wave (2*n,1) x)).toReal := ENNReal.toReal_nonneg
    nlinarith only [hC, mul_nonneg hC he]
end GsqgSingular.WeightedPairing
