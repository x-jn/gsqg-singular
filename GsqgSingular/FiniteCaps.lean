/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LayerBounds
public import GsqgSingular.SchauderProfiles
public import GsqgSingular.ClockOuter

@[expose] public section

/-!
# The threshold is chosen before the trial point

Only the threshold may depend on the row. The normalized derivative
bound D must be independent of the clock threshold and row.
-/

noncomputable section
open Set Real
namespace GsqgSingular.FiniteHistory
open SmoothStability SmoothLimit Schauder Scales LayerScale StripLimit

variable {b first c C D : ℝ} {lo hi : ℕ → ℝ}
  {g : Lengths} {q : ℕ → Path} {n i : ℕ} {t : ℝ}

def cost (b first C : ℝ) : ℕ → ℝ
  | 0 => first⁻¹
  | i+1 => (2 * exp (C * L b i)) / w b i

theorem inverse_le (hg : Growth b c C n g) (hi : i ≤ n)
    (ht : t ∈ Icc 0 (T b)) : (width b first g i t)⁻¹ ≤ cost b first C i := by
  cases i with
  | zero => exact le_rfl
  | succ i =>
    rw [width_succ, inv_div, cost]
    exact div_le_div_of_nonneg_right (hg.upper (Nat.le_of_succ_le hi) ht) (w_pos _ _).le

def controlled (b first D : ℝ) (n : ℕ) (g : Lengths) (q : ℕ → Path) (t : ℝ) : Prop :=
  ∀ i ≤ n, ∀ v : List Bool, v.length ≤ 4 → ∀ x ∈ cell,
    width b first g i t ^ 4 * |differential v (q i t) x| ≤ D * Q b i ^ D

def envelope (b first C D : ℝ) (lo hi : ℕ → ℝ) (i : ℕ) :=
  (|lo i| + |hi i|) * (D * Q b i ^ D * cost b first C i ^ 4)

theorem envelope_le (hD : 0 < D) (hf : 0 < first)
    (hg : Growth b c C n g) (ht : t ∈ Icc 0 (T b)) (hd : controlled b first D n g q t)
    {a : ℝ} (ha : a ∈ Icc (lo i) (hi i)) (hi' : i ≤ n)
    {v : List Bool} (hv : v.length ≤ 4) {x : Point} (hx : x ∈ cell) :
    ‖a * differential v (q i t) x‖ ≤ envelope b first C D lo hi i := by
  have hδ := hg.width hf hi' ht
  have hM := mul_pos hD (Real.rpow_pos_of_pos (Q_pos b i) D)
  have ha' : |a| ≤ |lo i| + |hi i| := by
    rw [abs_le]
    constructor <;> linarith [ha.1,ha.2,abs_nonneg (lo i),abs_nonneg (hi i),
      neg_le_abs (lo i),le_abs_self (hi i)]
  rw [envelope, Real.norm_eq_abs, abs_mul]
  apply mul_le_mul ha' _ (abs_nonneg _) (by positivity)
  calc
    _ = (width b first g i t ^ 4 * |differential v (q i t) x|) *
        ((width b first g i t)⁻¹) ^ 4 := by rw [inv_pow]; field_simp
    _ ≤ _ := mul_le_mul (hd i hi' v hv x hx)
      (pow_le_pow_left₀ (by positivity) (inverse_le hg hi' ht) _) (by positivity) hM.le

def threshold (b first C D : ℝ) (lo hi : ℕ → ℝ) (n : ℕ) :=
  Real.sqrt (3^4 * (∑ i ∈ Finset.range (n+1), |envelope b first C D lo hi i|)^2)

theorem h4_bound (hD : 0 < D) (hf : 0 < first)
    (hg : Growth b c C n g) (ht : t ∈ Icc 0 (T b)) (hd : controlled b first D n g q t)
    {a : ℕ → ℝ} (ha : ∀ i, a i ∈ Icc (lo i) (hi i))
    (hr : ∀ i, SmoothPeriodic (q i t))
    (f : Smooth) (he : ∀ x, f.val x = ∑ i ∈ Finset.range (n+1), a i * q i t x) :
    Clock.h4 f.val ≤ threshold b first C D lo hi n := by
  refine Real.sqrt_le_sqrt (energy_le_of_jets 4 f (fun v hv => ?_))
  refine (ContinuousMap.norm_le _ (Finset.sum_nonneg (fun _ _ => abs_nonneg _))).2 fun x => ?_
  rw [jet_eq, funext he, differential_sum _ a (fun i => q i t) (fun i _ => hr i) v]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi' =>
    (envelope_le hD hf hg ht hd (ha i) (Nat.le_of_lt_succ (Finset.mem_range.mp hi'))
      hv x.property).trans (le_abs_self _))

end GsqgSingular.FiniteHistory
