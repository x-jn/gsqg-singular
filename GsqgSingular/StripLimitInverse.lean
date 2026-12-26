/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitKernel
public import GsqgSingular.Rescale

@[expose] public section

/-!
# Recovering scalar derivatives from the physical velocity

For each smooth row the two coordinate partials are the fractional
Laplacian of order 2−α applied to the components of (u₂,−u₁).
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.StripLimit.Inverse
open PV Synthesis SmoothLimit

variable {α β : ℝ} {p f : Field} {v : Point → Point}

-- The change of variables follows the proof in PVSymbol.lean.
-- Only positivity of the order is required for its zero-frequency case.
private theorem rotate_dilate {c : ℂ} (hc : c ≠ 0) (g : ℂ → ℝ) :
    (∫ z : ℂ, g (c * z)) = (‖c‖ ^ 2)⁻¹ * ∫ z : ℂ, g z := by
  have hr := norm_pos_iff.mpr hc
  have hrc : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let u : ℂ := c / (‖c‖ : ℂ)
  have h₁ : ‖u‖ = 1 := by
    rw [show u = c / (‖c‖ : ℂ) from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr.le, div_self hr.ne']
  have hu : u ≠ 0 := norm_pos_iff.mp (by rw [h₁]; exact zero_lt_one)
  let e : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toEquiv := Equiv.mulLeft₀ u hu
      map_add' := fun x y => mul_add u x y
      map_smul' := fun r x => mul_smul_comm r u x
      norm_map' := fun x => (norm_mul u x).trans (by rw [h₁, one_mul]) }
  have he : (fun z : ℂ => g (c * z)) = fun z : ℂ => g (‖c‖ • e z) := by
    funext z
    change g (c * z) = g (‖c‖ • (c / (‖c‖ : ℂ) * z))
    rw [Complex.real_smul, ← mul_assoc, mul_div_cancel₀ _ hrc]
  rw [he, e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun y => g (‖c‖ • y)), Measure.integral_comp_smul_of_nonneg volume g ‖c‖ (hR := hr.le),
    Complex.finrank_real_complex, smul_eq_mul]


private theorem phase_integral_pos (ha : 0 < α) (w : Point) :
    (∫ z : ℂ, phaseDefect α w z) = normal α * sqLen w ^ (α / 2) := by
  let c : ℂ := ⟨w.1,-w.2⟩
  have hc : ‖c‖ ^ 2 = sqLen w := by
    simp only [c, Complex.sq_norm, Complex.normSq_apply, sqLen]
    ring
  by_cases hz : c = 0
  · have h₁ : w.1 = 0 := congrArg Complex.re hz
    have h₂ : w.2 = 0 := neg_eq_zero.mp (congrArg Complex.im hz)
    simp [phaseDefect, pair, h₁, h₂, sqLen, Real.zero_rpow (by linarith : α / 2 ≠ 0)]
  have hr := norm_pos_iff.mpr hz
  have h := rotate_dilate hz (phaseDefect α (1,0))
  have he : (fun z => phaseDefect α (1,0) (c * z)) =
      fun z => ‖c‖ ^ (-2 - α) * phaseDefect α w z := by
    funext z
    have hpair : pair (1,0) (c * z) = pair w z := by
      simp [pair, c, Complex.mul_re]
    rw [phaseDefect, phaseDefect, hpair, radial, radial, norm_mul,
      Real.mul_rpow hr.le (norm_nonneg z)]
    ring
  rw [he, integral_const_mul] at h
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos hr (-2 - α)).ne'
  rw [h, ← hc, ← Real.rpow_natCast_mul hr.le, show (↑(2 : ℕ) : ℝ) * (α / 2) = α by
    push_cast; ring]
  rw [mul_comm (normal α), ← mul_assoc, ← Real.rpow_add hr,
    show -2 - α + α = -↑(2 : ℕ) by push_cast; ring,
    Real.rpow_neg hr.le, Real.rpow_natCast]
  rfl

theorem mode_integral (hb : 0 < β) (k : Mode) :
    (∫ z : ℂ, phaseDefect β (vec k) z) = normal β * freq k ^ β := by
  rw [phase_integral_pos hb, freq_rpow]
  rfl

/-- A mode-by-mode identity between two smooth fields is sufficient for
the absolutely convergent integral representation. -/
theorem integral_of_symbol (hb : 0 < β) (hu : β < 1)
    (hp : SmoothPeriodic p) (hf : SmoothPeriodic f)
    (hs : ∀ k, fourier f k = (freq k ^ β : ℝ) * fourier p k) (x : Point) :
    (∫ z, Terminal.density β p x z) = normal β * f x := by
  have hi (k : Mode) : Integrable (Terminal.term β p x k) :=
    (phase_integrable hb hu _).const_mul _
  have ht (k : Mode) : (∫ z, Terminal.term β p x k z) =
      normal β * (fourier f k * basis k x).re := by
    unfold Terminal.term
    rw [integral_const_mul, mode_integral hb, hs, mul_assoc, Complex.re_ofReal_mul]
    ring
  have hsum : Summable fun k => ∫ z, ‖Terminal.term β p x k z‖ := by
    refine ((moments hf).summable.mul_left (normal β)).of_nonneg_of_le
      (fun k => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
    simp only [Terminal.term, norm_mul, Real.norm_eq_abs, abs_of_nonneg (phaseDefect_nonneg _ _ _)]
    rw [integral_const_mul, mode_integral hb, hs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Wiener.power_nonneg β k)]
    have h := Complex.abs_re_le_norm (fourier p k * basis k x)
    rw [norm_mul, basis_norm, mul_one] at h
    exact (mul_le_mul_of_nonneg_right h (mul_nonneg (normal_positive hb hu).le
      (Wiener.power_nonneg β k))).trans_eq (by ring)
  rw [← Complex.volume_preserving_equiv_real_prod.integral_comp' (Terminal.density β p x)]
  change (∫ z : ℂ, Terminal.density β p x (coord z)) = _
  have h (z : ℂ) := (Terminal.density_hasSum β hp x z).tsum_eq
  simp_rw [← h, ← integral_tsum_of_summable_integral_norm hi hsum, ht, tsum_mul_left]
  rw [(Complex.hasSum_re (inversion_hasSum hf x)).tsum_eq, Complex.ofReal_re]

/-- Components after undoing J. -/
def rotated (b : Bool) (p : Point) : ℝ := if b then -p.1 else p.2

theorem rotated_norm (b : Bool) (p : Point) : ‖rotated b p‖ ≤ ‖p‖ := by
  cases b
  · exact norm_snd_le p
  · change ‖-p.1‖ ≤ ‖p‖
    rw [norm_neg]
    exact norm_fst_le p

theorem rotated_dist (b : Bool) (p q : Point) :
    dist (rotated b p) (rotated b q) ≤ dist p q := by
  cases b
  · exact le_max_right (dist p.1 q.1) _
  · change dist (-p.1) (-q.1) ≤ dist p q
    rw [dist_neg_neg]
    exact le_max_left _ (dist p.2 q.2)

theorem rotated_continuous (b : Bool) : Continuous (rotated b) := by
  cases b
  · exact continuous_snd
  · exact continuous_fst.neg

private theorem cancel_factor (α : ℝ) (k : Mode) (m : ℂ) (hm : k = 0 → m = 0) (z : ℂ) :
    Complex.I * m * z =
      (freq k ^ (2 - α) : ℝ) * (m * Complex.I * symbol α k * z) := by
  by_cases hk : k = 0
  · simp [hm hk]
  have h : (freq k ^ (2 - α) : ℝ) * symbol α k = 1 := by
    rw [symbol_eq_freq α hk, ← Real.rpow_add (freq_pos hk),
      show 2 - α + (α - 2) = 0 by ring, Real.rpow_zero]
  have hc := congrArg Complex.ofReal h
  rw [Complex.ofReal_mul, Complex.ofReal_one] at hc
  calc
    _ = ((freq k ^ (2 - α) : ℝ) * (symbol α k : ℂ)) * (Complex.I * m * z) := by rw [hc, one_mul]
    _ = _ := by ring

theorem inverse_symbol (hf : SmoothPeriodic f) (hv : VelocityLaw α f v)
    (b : Bool) (k : Mode) :
    fourier (differential [b] f) k =
      (freq k ^ (2 - α) : ℝ) * fourier (fun y => rotated b (v y)) k := by
  cases b
  · change fourier (fun y => fderiv ℝ f y (1,0)) k =
      (freq k ^ (2 - α) : ℝ) * fourier (fun y => (v y).2) k
    rw [FourierDeriv.fourier_fst (hf.1.of_le (by simp)) hf.2, (hv k).2]
    exact cancel_factor α k k.1 (fun h => by simp [h]) _
  · have he : (fun y => rotated true (v y)) = (-1:ℝ) • (fun y => (v y).1) := by
      funext y
      simp [rotated]
    rw [he, Rescale.fourier_smul, (hv k).1]
    change fourier (fun y => fderiv ℝ f y (0,1)) k = _
    rw [FourierDeriv.fourier_snd (hf.1.of_le (by simp)) hf.2,
      cancel_factor α k k.2 (fun h => by simp [h])]
    push_cast
    ring

theorem inverse_smooth (ha : 1 < α) (hb : α < 2) (hf : SmoothPeriodic f)
    (hc : ContDiff ℝ ∞ v) (hp : Periodic v) (hv : VelocityLaw α f v)
    (b : Bool) (x : Point) :
    (∫ z, Terminal.density (2 - α) (fun y => rotated b (v y)) x z) =
      normal (2 - α) * fderiv ℝ f x (SmoothStability.Spatial.dir b) := by
  have h : SmoothPeriodic (fun y => rotated b (v y)) :=
    ⟨by cases b; exact hc.snd; exact hc.fst.neg,
      fun y k => congrArg (rotated b) (hp y k)⟩
  exact integral_of_symbol (sub_pos.mpr hb) (by linarith) h (differential_smooth [b] hf)
    (inverse_symbol hf hv b) x

end GsqgSingular.StripLimit.Inverse
