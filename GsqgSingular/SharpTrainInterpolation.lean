/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.WienerCharge
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

/-!
# Logarithm-free interpolation of the periodic Wiener control

A moving scale R balances the conserved scalar square mean and the
order-three Sobolev energy. The two-dimensional auxiliary lattice sum
is bounded by a product of two one-dimensional telescoping sums.
-/

noncomputable section
namespace GsqgSingular.SharpTrain

variable {α R d : ℝ} {f : Field}

private def line (d R : ℝ) (n : ℤ) : ℝ := (R + 1 + |(n:ℝ)|) ^ (-d-1)

private theorem line_nonneg (hR : 0 < R) (d : ℝ) (n : ℤ) : 0 ≤ line d R n := by
  unfold line
  positivity

private theorem telescope (hd : 0 < d) (hd' : d ≤ 1) {x : ℝ} (hx : 0 < x) :
    d * (x+1)^(-d-1) ≤ x^(-d) - (x+1)^(-d) := by
  have hp := add_pos hx zero_lt_one
  have h := rpow_one_add_le_one_add_mul_self (s := x/(x+1)-1)
    (by linarith only [div_nonneg hx.le hp.le]) hd.le hd'
  rw [show 1+(x/(x+1)-1) = x/(x+1) by ring, Real.div_rpow hx.le hp.le,
    show 1 + d * (x/(x+1)-1) = 1 - d/(x+1) by field_simp; ring] at h
  have he : (x+1)^(-d) = x^(-d)*(x^d/(x+1)^d) := by
    rw [Real.rpow_neg hp.le, Real.rpow_neg hx.le]
    have hq := Real.rpow_pos_of_pos hx d
    field_simp
  have hb := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx.le (-d))
  rw [← he, mul_sub, mul_one] at hb
  calc
    _ = (x+1)^(-d)*(d/(x+1)) := by rw [Real.rpow_sub hp, Real.rpow_one]; ring
    _ ≤ x^(-d)*(d/(x+1)) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hx (le_add_of_nonneg_right zero_le_one) (neg_nonpos.mpr hd.le))
      (by positivity)
    _ ≤ _ := by linarith only [hb]

private theorem line_sum (hd : 0 < d) (hd' : d ≤ 1) (hR : 0 < R) :
    ∃ c, HasSum (line d R) c ∧ 0 ≤ c ∧ c ≤ 2 * R^(-d) / d := by
  let V (n : ℕ) := (R + n)^(-d)
  have hs (N : ℕ) : ∑ n ∈ Finset.range N, line d R n ≤ R^(-d)/d := by
    rw [le_div_iff₀ hd, mul_comm, Finset.mul_sum]
    have hx (n : ℕ) : d * line d R n ≤ V n - V (n+1) := by
      simp only [line, V, Int.cast_natCast, Nat.abs_cast, Nat.cast_add, Nat.cast_one]
      rw [add_right_comm R 1, ← add_assoc]
      exact telescope hd hd' (by positivity)
    refine (Finset.sum_le_sum (fun n _ => hx n)).trans ?_
    rw [Finset.sum_range_sub']
    exact (sub_le_self _ (by unfold V; positivity)).trans_eq (by simp [V])
  have ht : Summable (fun n : ℕ => line d R n) :=
    summable_of_sum_range_le (fun _ => line_nonneg hR _ _) hs
  let y := ∑' n : ℕ, line d R n
  have hy : y ≤ R^(-d)/d := ht.tsum_le_of_sum_range_le hs
  have hn : HasSum (fun n : ℕ => line d R (-(n:ℤ))) y :=
    ht.hasSum.congr_fun (fun n => by simp [line])
  have h := HasSum.of_nat_of_neg (f := line d R) ht.hasSum hn
  refine ⟨_, h, HasSum.nonneg (line_nonneg hR d) h, ?_⟩
  change y+y-line d R 0 ≤ _
  rw [show 2 * R^(-d)/d = R^(-d)/d + R^(-d)/d by ring]
  exact (sub_le_self _ (line_nonneg hR _ _)).trans (add_le_add hy hy)

private theorem plane (hd : 0 < d) (hd' : d ≤ 1) (hR : 0 < R) (s : Finset Mode) :
    ∑ k ∈ s, line d R k.1 * line d R k.2 ≤ (2 * R^(-d) / d)^2 := by
  obtain ⟨c,hc,h₀,h₁⟩ := line_sum hd hd' hR
  have h := hc.mul hc (hc.summable.mul_of_nonneg hc.summable
    (line_nonneg hR d) (line_nonneg hR d))
  have hs := h.summable.sum_le_tsum s (fun k _ => mul_nonneg
    (line_nonneg hR _ _) (line_nonneg hR _ _))
  rw [h.tsum_eq, ← sq] at hs
  exact hs.trans (pow_le_pow_left₀ h₀ h₁ _)

private theorem coord (hd : 0 < d) (hd' : d ≤ 1) (hR : 1 ≤ R) {Y : ℝ} (hY : R ≤ Y)
    {n : ℤ} (hn : |(n:ℝ)| ≤ Y) : Y^(-d-1) ≤ 9 * line d R n := by
  have hr := zero_lt_one.trans_le hR
  have hy := hr.trans_le hY
  have hb : R+1+|(n:ℝ)| ≤ 3*Y := by linarith only [hR,hY,hn]
  have hw : (3*Y)^(-d-1) ≤ line d R n :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hb (by linarith)
  have h₃ : (3:ℝ)^(d+1) ≤ 9 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
      (show d+1 ≤ 2 by linarith)).trans_eq ?_
    norm_num
  refine le_trans ?_ (mul_le_mul h₃ hw (by positivity) (by norm_num))
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hy.le, ← mul_assoc,
    ← Real.rpow_add (by norm_num : (0:ℝ) < 3),
    show d+1+(-d-1) = 0 by ring, Real.rpow_zero, one_mul]

private def radius (R : ℝ) (k : Mode) : ℝ := max R (freq k)

private theorem factor (ha : 1 < α) (hu : α < 2) (hR : 1 ≤ R) (k : Mode) :
    freq k ^ α ≤ 9 * Real.sqrt (line (2-α) R k.1 * line (2-α) R k.2) * radius R k ^ 3 := by
  let Y := radius R k
  have hr := zero_lt_one.trans_le hR
  have hY : R ≤ Y := le_max_left _ _
  have hf : freq k ≤ Y := le_max_right _ _
  have hy := hr.trans_le hY
  have hd := sub_pos.mpr hu
  have hd' : 2-α ≤ 1 := by linarith
  have hx := coord hd hd' hR hY ((abs_fst_le_freq k).trans hf)
  have hz := coord hd hd' hR hY ((abs_snd_le_freq k).trans hf)
  have he : Y^(-(2-α)-1) ≤ 9 * Real.sqrt (line (2-α) R k.1 * line (2-α) R k.2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (line_nonneg hr _ _) (line_nonneg hr _ _)), sq]
    exact (mul_le_mul hx hz (by positivity)
      (mul_nonneg (by norm_num) (line_nonneg hr _ _))).trans_eq (by ring)
  refine (Real.rpow_le_rpow (freq_nonneg _) hf (zero_lt_one.trans ha).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (pow_nonneg hy.le 3))
  change Y^α ≤ Y^(-(2-α)-1)*Y^3
  rw [← Real.rpow_natCast, ← Real.rpow_add hy]
  exact le_of_eq (by congr 1; push_cast; ring)

private theorem radius_bound (hR : 1 ≤ R) (k : Mode) :
    (radius R k ^ 3)^2 ≤ R^6 + hsWeight 3 k := by
  have hr := zero_lt_one.trans_le hR
  rw [radius, ← pow_mul, show 3*2 = (6:ℕ) by rfl]
  rcases le_total (freq k) R with hh | hh
  · rw [max_eq_left hh]
    exact le_add_of_nonneg_right (Triad.weight_nonneg _ _)
  · rw [max_eq_right hh]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ R^6))
    rw [hsWeight, show 6 = (2:ℕ)*3 by rfl, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) _

/-- Scalar square mean with the normalization of the Fourier coefficients. -/
def scalarSq (f : Field) := mean (fun x => f x ^ 2)

theorem scalar_sum (hf : SmoothPeriodic f) :
    HasSum (fun k => ‖fourier f k‖^2) (scalarSq f) :=
  Parseval.parseval hf.1.continuous

theorem scalar_le (hf : SmoothPeriodic f) : scalarSq f ≤ hsEnergy 3 (fourier f) := by
  have hw (k : Mode) : 1 ≤ hsWeight 3 k :=
    one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))
  rw [← (scalar_sum hf).tsum_eq]
  exact (scalar_sum hf).summable.tsum_le_tsum
    (fun k => le_mul_of_one_le_left (sq_nonneg _) (hw k)) (Wiener.summable_hs hf 3)

theorem scalar_pos (hf : SmoothPeriodic f) (he : 0 < hsEnergy 3 (fourier f)) :
    0 < scalarSq f := by
  by_contra! hn
  have hs := scalar_sum hf
  have hz (k : Mode) : fourier f k = 0 := by
    have h := hs.summable.le_tsum k (fun _ _ => sq_nonneg _)
    rw [hs.tsum_eq] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (h.trans hn) (sq_nonneg _)))
  simp [hsEnergy,hz] at he

/-- Radius-dependent Cauchy bound on any finite set of frequencies.
The same estimate controls a low disk and a high exterior separately. -/
theorem finite_scaled (ha : 1 < α) (hu : α < 2) (f : Field) (hR : 1 ≤ R)
    (s : Finset Mode) :
    ∑ k ∈ s, freq k ^ α * ‖fourier f k‖ ≤ (18 * R^(-(2-α))/(2-α)) *
      Real.sqrt (∑ k ∈ s, (max R (freq k) ^ 3 * ‖fourier f k‖)^2) := by
  have hr := zero_lt_one.trans_le hR
  have hd := sub_pos.mpr hu
  let U (k : Mode) := 9 * Real.sqrt (line (2-α) R k.1 * line (2-α) R k.2)
  let V (k : Mode) := radius R k ^ 3 * ‖fourier f k‖
  have hU : Real.sqrt (∑ k ∈ s, U k ^ 2) ≤ 18 * R^(-(2-α))/(2-α) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have he (k) : U k ^ 2 = 9^2 * (line (2-α) R k.1 * line (2-α) R k.2) := by
      dsimp only [U]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (line_nonneg hr _ _) (line_nonneg hr _ _))]
    simp_rw [he]
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (plane hd (by linarith) hr s) (by positivity)).trans_eq
      (by ring)
  calc
    _ ≤ ∑ k ∈ s, U k * V k := by
      refine Finset.sum_le_sum fun k _ => ?_
      dsimp only [V]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (factor ha hu hR k) (norm_nonneg _)
    _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt s U V).trans
      (mul_le_mul_of_nonneg_right hU (Real.sqrt_nonneg _))

theorem scaled_bound (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f) (hR : 1 ≤ R) :
    (wiener α f).toReal ≤ (18 * R^(-(2-α))/(2-α)) *
      Real.sqrt (R^6 * scalarSq f + hsEnergy 3 (fourier f)) := by
  have hr := zero_lt_one.trans_le hR
  have hd := sub_pos.mpr hu
  rw [← Wiener.tsum_eq ha hu.le hf]
  refine (Wiener.summable ha hu.le hf).tsum_le_of_sum_le fun s => ?_
  refine (finite_scaled ha hu f hR s).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply Real.sqrt_le_sqrt
  have hs := ((scalar_sum hf).mul_left (R^6)).add (Wiener.summable_hs hf 3).hasSum
  have hu' := hs.summable.sum_le_tsum s (fun k _ => add_nonneg
    (mul_nonneg (by positivity) (sq_nonneg _))
    (mul_nonneg (Triad.weight_nonneg _ _) (sq_nonneg _)))
  rw [hs.tsum_eq] at hu'
  refine le_trans (Finset.sum_le_sum ?_) hu'
  intro k _
  change (radius R k ^ 3 * ‖fourier f k‖)^2 ≤
    R^6 * ‖fourier f k‖^2 + hsWeight 3 k * ‖fourier f k‖^2
  rw [mul_pow, ← add_mul]
  exact mul_le_mul_of_nonneg_right (radius_bound hR k) (sq_nonneg _)

def slopeExponent (α : ℝ) := (1+α)/3
def cost (α L : ℝ) := 18 * Real.sqrt 2 / (2-α) * L^((2-α)/6)
def lifted (α : ℝ) (f : Field) := hsEnergy 3 (fourier f) ^ slopeExponent α

private theorem balance {E L : ℝ} (hL : 0 < L) (hE : 0 < E) (α : ℝ) :
    let R := (E/L)^((1:ℝ)/6)
    (18 * R^(-(2-α))/(2-α)) * Real.sqrt (R^6 * L + E) =
      cost α L * Real.sqrt (E ^ slopeExponent α) := by
  dsimp only
  rw [← Real.rpow_mul_natCast (div_nonneg hE.le hL.le),
    show ((1:ℝ)/6)*↑(6:ℕ) = 1 by norm_num, Real.rpow_one, div_mul_cancel₀ _ hL.ne',
    ← two_mul, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul (div_nonneg hE.le hL.le),
    show (1:ℝ)/6 * (-(2-α)) = -((2-α)/6) by ring, Real.div_rpow hE.le hL.le,
    Real.rpow_neg hL.le, div_inv_eq_mul, Real.sqrt_eq_rpow E,
    Real.sqrt_eq_rpow (E ^ slopeExponent α), ← Real.rpow_mul hE.le]
  have he : E^(-((2-α)/6)) * E^((1:ℝ)/2) = E^(slopeExponent α * (1/2)) := by
    rw [← Real.rpow_add hE]
    unfold slopeExponent
    congr 1
    ring
  rw [← he, cost]
  ring

/-- Critical interpolation with no loss at the summability threshold.
The actual scalar square mean can be used as the low-frequency factor. -/
theorem interpolation (ha : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f)
    (he : 0 < hsEnergy 3 (fourier f)) :
    (wiener α f).toReal ≤ cost α (scalarSq f) * Real.sqrt (lifted α f) := by
  have hL := scalar_pos hf he
  have hR : 1 ≤ (hsEnergy 3 (fourier f) / scalarSq f)^((1:ℝ)/6) :=
    Real.one_le_rpow ((one_le_div hL).mpr (scalar_le hf)) (by norm_num)
  exact (scaled_bound ha hu hf hR).trans_eq (balance hL he α)

end GsqgSingular.SharpTrain
