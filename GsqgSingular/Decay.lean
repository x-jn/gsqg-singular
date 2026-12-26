/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Decay.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.FourierDeriv
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Polynomially weighted absolute convergence of the Fourier series

For the multiplier in `in:eq` and the smooth solutions in `ou:local`, use
angular frequencies on the lattice ℤ². Four extra integrations by parts
give a separable summable majorant. The argument includes the zero mode.
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff

namespace GsqgSingular.Decay

/-- The weight here uses the sum of absolute values of the two angular frequencies. -/
def weight (k : Mode) : ℝ := 1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|

theorem one_le_weight (k : Mode) : 1 ≤ weight k :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))

theorem weight_pos (k : Mode) : 0 < weight k :=
  zero_lt_one.trans_le (one_le_weight k)

theorem summable_line : Summable (fun n : ℤ => 1 / (1 + |(n : ℝ)|)^2) := by
  have h := (summable_nat_add_iff 1).mpr ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide))
  apply Summable.of_nat_of_neg
  · simpa [add_comm] using h
  · simpa [add_comm] using h

theorem summable_plane : Summable (fun k : Mode => 1 / weight k ^ 4) := by
  have h := summable_line.mul_of_nonneg summable_line (fun _ => by positivity)
    (fun _ => by positivity)
  refine h.of_nonneg_of_le (fun k => by positivity) ?_
  intro k
  rw [one_div_mul_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have h₁ : 1 + |(k.1 : ℝ)| ≤ weight k := le_add_of_nonneg_right (abs_nonneg _)
  have h₂ : 1 + |(k.2 : ℝ)| ≤ weight k := by
    unfold weight
    rw [add_right_comm]
    exact le_add_of_nonneg_right (abs_nonneg _)
  calc
    _ ≤ weight k ^ 2 * weight k ^ 2 := by gcongr
    _ = _ := by ring

/-- Strip off four powers of decay, enough to dominate the full plane. -/
theorem summable_weighted_of_bound {a : Mode → ℂ} (m : ℕ) {C : ℝ}
    (ha : ∀ k, weight k ^ (m + 4) * ‖a k‖ ≤ C) :
    Summable (fun k => weight k ^ m * ‖a k‖) := by
  refine (summable_plane.mul_left C).of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (weight_pos k).le _) (norm_nonneg _)) ?_
  intro k
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos (weight_pos k) _)]
  calc
    _ = weight k ^ (m + 4) * ‖a k‖ := by rw [pow_add]; ring
    _ ≤ C := ha k

/-- A recursive sum of normalized L¹ seminorms of derivatives. -/
def envelope : ℕ → Field → ℝ
  | 0, f => ((2 * π) ^ 2)⁻¹ * ∫ z in cell, ‖f z‖
  | n + 1, f => envelope n f +
    envelope n (fun x => fderiv ℝ f x (1,0)) +
    envelope n (fun x => fderiv ℝ f x (0,1))

theorem norm_fourier_le (f : Field) (k : Mode) :
    ‖fourier f k‖ ≤ envelope 0 f := by
  unfold fourier
  rw [norm_smul, Real.norm_of_nonneg (by positivity), envelope]
  refine mul_le_mul_of_nonneg_left (le_trans (norm_integral_le_integral_norm _) ?_) (by positivity)
  simp [Complex.norm_exp, Complex.norm_real]

theorem smooth_periodic_deriv {f : Field} (hf : SmoothPeriodic f) (v : Point) :
    SmoothPeriodic (fun x => fderiv ℝ f x v) :=
  ⟨(hf.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    fun x k => by dsimp only; rw [Quotient.periodic_fderiv hf.2]⟩

/-- The argument is quantitative, so the same seminorms work for families. -/
theorem rapid_of_derivatives
    (h₁ : ∀ g, SmoothPeriodic g → ∀ k : Mode,
      fourier (fun x => fderiv ℝ g x (1,0)) k = Complex.I * k.1 * fourier g k)
    (h₂ : ∀ g, SmoothPeriodic g → ∀ k : Mode,
      fourier (fun x => fderiv ℝ g x (0,1)) k = Complex.I * k.2 * fourier g k)
    {f : Field} (hf : SmoothPeriodic f) (m : ℕ) (k : Mode) :
    weight k ^ m * ‖fourier f k‖ ≤ envelope m f := by
  induction m generalizing f with
  | zero => simpa only [pow_zero, one_mul] using norm_fourier_le f k
  | succ m ih =>
    have h := add_le_add (add_le_add (ih hf) (ih (smooth_periodic_deriv hf (1,0))))
      (ih (smooth_periodic_deriv hf (0,1)))
    rw [h₁ f hf, h₂ f hf] at h
    simp only [norm_mul, Complex.norm_I, Complex.norm_intCast, one_mul] at h
    rw [envelope, pow_succ]
    unfold weight at h ⊢
    convert h using 1
    ring


theorem wavelength_lower {k : Mode} (hk : k ≠ 0) :
    1 ≤ (k.1 : ℝ)^2 + (k.2 : ℝ)^2 := by
  have h : 0 < k.1^2 + k.2^2 := by
    by_cases h₁ : k.1 = 0
    · have h₂ : k.2 ≠ 0 := fun h => hk (Prod.ext h₁ h)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₂)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₁) (sq_nonneg _)
  have h' : (1 : ℤ) ≤ k.1^2 + k.2^2 := h
  exact_mod_cast h'

/-- This is the squared Euclidean symbol bound used after (ou:moser).
The zero Fourier component is covered by the convention in the equation. -/
theorem symbol_bound {α : ℝ} (hα : α ≤ 1) (k : Mode) :
    ((k.1 : ℝ)^2 + (k.2 : ℝ)^2) * symbol α k ^ 2 ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk]
  have h := wavelength_lower hk
  have hpos := zero_lt_one.trans_le h
  rw [pow_two (symbol α k), symbol, ite_eq_right hk, ← Real.rpow_add hpos,
    mul_comm, ← Real.rpow_add_one hpos.ne']
  exact Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)

theorem fst_symbol_bound {α : ℝ} (hα : α ≤ 1) (k : Mode) :
    |(k.1 : ℝ) * symbol α k| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, mul_pow]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _))
    (sq_nonneg _)).trans (symbol_bound hα k)

theorem snd_symbol_bound {α : ℝ} (hα : α ≤ 1) (k : Mode) :
    |(k.2 : ℝ) * symbol α k| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, mul_pow]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _))
    (sq_nonneg _)).trans (symbol_bound hα k)

theorem velocity_energy {α : ℝ} {f : Field} {v : Point → Point} (hα : α ≤ 1)
    (hv : VelocityLaw α f v) (k : Mode) :
    ‖fourier (fun x => (v x).1) k‖ ^ 2 + ‖fourier (fun x => (v x).2) k‖ ^ 2 ≤
      ‖fourier f k‖ ^ 2 := by
  rw [(hv k).1, (hv k).2]
  simp only [norm_mul, norm_neg, Complex.norm_I, Complex.norm_intCast, Complex.norm_real,
    Real.norm_eq_abs, mul_one, mul_pow, sq_abs]
  calc
    _ = (((k.1 : ℝ)^2 + (k.2 : ℝ)^2) * symbol α k ^ 2) * ‖fourier f k‖ ^ 2 := by ring
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) (symbol_bound hα k)


/-- Inhomogeneous Sobolev weight for the angular Laplacian. -/
def sobolevWeight (m : ℕ) (k : Mode) : ℝ :=
  (1 + (k.1 : ℝ)^2 + (k.2 : ℝ)^2) ^ m

theorem sobolevWeight_nonneg (m : ℕ) (k : Mode) : 0 ≤ sobolevWeight m k := by
  unfold sobolevWeight
  positivity

theorem sobolevWeight_le (m : ℕ) (k : Mode) :
    sobolevWeight m k ≤ weight k ^ (2 * m) := by
  rw [sobolevWeight, pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  unfold weight
  rw [← sq_abs (k.1 : ℝ), ← sq_abs (k.2 : ℝ)]
  nlinarith [abs_nonneg (k.1 : ℝ), abs_nonneg (k.2 : ℝ),
    mul_nonneg (abs_nonneg (k.1 : ℝ)) (abs_nonneg (k.2 : ℝ))]


theorem rapid {f : Field} (hf : SmoothPeriodic f) (m : ℕ) (k : Mode) :
    weight k ^ m * ‖fourier f k‖ ≤ envelope m f :=
  rapid_of_derivatives
    (fun _ hg => FourierDeriv.fourier_fst (hg.1.of_le (by simp)) hg.2)
    (fun _ hg => FourierDeriv.fourier_snd (hg.1.of_le (by simp)) hg.2) hf m k

theorem summable_fourier {f : Field} (hf : SmoothPeriodic f) (m : ℕ) :
    Summable (fun k : Mode => (1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ m * ‖fourier f k‖) :=
  summable_weighted_of_bound m (rapid hf (m+4))

theorem summable_norm_fourier {f : Field} (hf : SmoothPeriodic f) :
    Summable (fun k => ‖fourier f k‖) := by
  simpa only [pow_zero, one_mul] using summable_fourier hf 0

theorem summable_sobolev {f : Field} (hf : SmoothPeriodic f) (m : ℕ) :
    Summable (fun k => sobolevWeight m k * ‖fourier f k‖ ^ 2) := by
  refine ((summable_fourier hf (2*m)).mul_right (envelope 0 f)).of_nonneg_of_le
    (fun k => mul_nonneg (sobolevWeight_nonneg m k) (sq_nonneg _)) ?_
  intro k
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (sobolevWeight_le m k) (norm_nonneg _))
    (norm_fourier_le _ _) (norm_nonneg _)
    (mul_nonneg (pow_nonneg (weight_pos k).le _) (norm_nonneg _))

/-- The multiplier estimate in the proof of ou:local. The vector norm
is Euclidean at each frequency, matching the symbol estimate above. -/
theorem sobolev_contraction {α : ℝ} {f : Field} {v : Point → Point}
    (hα : α ≤ 1) (hf : SmoothPeriodic f) (hv : VelocityLaw α f v) (m : ℕ) :
    let E := fun k => sobolevWeight m k *
      (‖fourier (fun x => (v x).1) k‖ ^ 2 + ‖fourier (fun x => (v x).2) k‖ ^ 2)
    Summable E ∧ ∑' k, E k ≤ ∑' k, sobolevWeight m k * ‖fourier f k‖ ^ 2 := by
  intro E
  have hle (k : Mode) : E k ≤ sobolevWeight m k * ‖fourier f k‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (velocity_energy hα hv k) (sobolevWeight_nonneg _ _)
  have hs := summable_sobolev hf m
  have hv' : Summable E := hs.of_nonneg_of_le
    (fun k => mul_nonneg (sobolevWeight_nonneg _ _) (add_nonneg (sq_nonneg _) (sq_nonneg _))) hle
  exact ⟨hv', hv'.tsum_le_tsum hle hs⟩

end GsqgSingular.Decay
