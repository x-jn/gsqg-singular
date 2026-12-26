module

public import GsqgSingular.TriadDefs
public import GsqgSingular.Velocity
public import GsqgSingular.Parseval

@[expose] public section

/-!
# Absolute convergence and cancellation of the drift form

Write the three frequencies as k, p and q = −k−p. The first and second belong
to the error and the third to the background. Exchanging the first two modes
leaves the third unchanged. Absolute convergence is established before the
exchange. The final estimate uses only the squared ℓ² norm of the error.
-/

noncomputable section
namespace GsqgSingular.DriftSum

/-- The unpaired contribution to the normalized integral of −e De · ∇W. -/
def term (α : ℝ) (a b : Mode → ℂ) (x : Mode × Mode) : ℂ :=
  a x.1 * rhsTerm α a b x.2 (-x.1 - x.2)

private theorem wedge_neg (k p : Mode) : wedge p (-k - p) = wedge k p := by
  simp only [wedge, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

private theorem wedge_estimate (k p : Mode) :
    |wedge k p| ≤ 2 * (Decay.weight k * Decay.weight p) := by
  have h₁ (n : Mode) : |(n.1 : ℝ)| ≤ Decay.weight n := Synthesis.north_bound n
  have h₂ (n : Mode) : |(n.2 : ℝ)| ≤ Decay.weight n := by
    simpa only [Synthesis.west, abs_neg] using Synthesis.west_bound n
  rw [wedge, two_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (h₁ k) (h₂ p) (abs_nonneg _) (Decay.weight_pos _).le)
    (mul_le_mul (h₂ k) (h₁ p) (abs_nonneg _) (Decay.weight_pos _).le)

/-- The unreflected sum itself converges absolutely. This auxiliary step
requires one Fourier moment of e, which disappears after symmetrization. -/
theorem summable {α : ℝ} (hu : α ≤ 2) {e W : Field} (he : SmoothPeriodic e)
    (hW : SmoothPeriodic W) :
    Summable (term α (fourier e) (fourier W)) := by
  have hs : Summable (fun k => Decay.weight k * ‖fourier e k‖) := by
    simpa only [pow_one] using Synthesis.moments he 1
  have hn (k : Mode) : 0 ≤ Decay.weight k * ‖fourier e k‖ :=
    mul_nonneg (Decay.weight_pos k).le (norm_nonneg _)
  have h := hs.mul_of_nonneg hs hn hn
  refine (h.mul_left (2 * Decay.envelope 0 W)).of_norm_bounded ?_
  rintro ⟨k,p⟩
  simp only [term, rhsTerm, wedge_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ‖fourier e k‖ * ((2 * (Decay.weight k * Decay.weight p) * 1 *
        ‖fourier e p‖) * Decay.envelope 0 W) := by
      have hk := Decay.weight_pos k
      have hp := Decay.weight_pos p
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply mul_le_mul _ (by simpa only [pow_zero, one_mul] using Decay.rapid hW 0 (-k-p)) (norm_nonneg _) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul (wedge_estimate k p) (Synthesis.symbol_bound α hu p)
        (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Symmetrization occurs before taking absolute values. -/
theorem swap_identity (α : ℝ) (a b : Mode → ℂ) (k p : Mode) :
    term α a b (k,p) + term α a b (p,k) =
      (drift α p (-k-p) : ℂ) * a k * a p * b (-k-p) := by
  have hq : -p - k = -k - p := by rw [sub_eq_add_neg, add_comm, sub_eq_add_neg]
  have hp : p + (-k - p) = -k := by rw [add_comm, sub_add_cancel]
  have hw : wedge p k = -wedge k p := by unfold wedge; ring
  simp only [term, rhsTerm, drift, wedge_neg, hp, Constant.symbol_neg]
  rw [hq, hw]
  push_cast
  ring

private theorem majorant_hasSum {a b : Mode → ℂ} {A B α : ℝ}
    (ha : HasSum (fun k => ‖a k‖ ^ 2) A)
    (hb : HasSum (fun q => freq q ^ α * ‖b q‖) B) (C : ℝ) :
    HasSum (fun x : Mode × Mode => C * (freq (-x.1-x.2) ^ α * ‖b (-x.1-x.2)‖) *
      ((‖a x.1‖ ^ 2 + ‖a x.2‖ ^ 2) / 2)) (C * B * A) := by
  have hs := ha.mul hb (ha.summable.mul_of_nonneg hb.summable (fun _ => sq_nonneg _)
    (fun q => mul_nonneg (Real.rpow_nonneg (by unfold freq; positivity) _) (norm_nonneg _)))
  let t := Equiv.prodCongrRight (fun k : Mode => Equiv.subLeft (-k))
  have h : HasSum (fun x : Mode × Mode =>
      ‖a x.1‖ ^ 2 * (freq (-x.1-x.2) ^ α * ‖b (-x.1-x.2)‖)) (A * B) :=
    t.hasSum_iff.mpr hs
  have h' := ((h.add ((Equiv.prodComm Mode Mode).hasSum_iff.mpr h)).div_const 2).mul_left C
  rw [show C * ((A * B + A * B) / 2) = C * B * A by ring] at h'
  refine h'.congr_fun ?_
  rintro ⟨k,p⟩
  have hq : -p - k = -k - p := by rw [sub_eq_add_neg, add_comm, sub_eq_add_neg]
  change C * (freq (-k-p) ^ α * ‖b (-k-p)‖) * ((‖a k‖ ^ 2 + ‖a p‖ ^ 2) / 2) =
    C * ((‖a k‖ ^ 2 * (freq (-k-p) ^ α * ‖b (-k-p)‖) +
      ‖a p‖ ^ 2 * (freq (-p-k) ^ α * ‖b (-p-k)‖)) / 2)
  rw [hq]
  ring

/-- The bound holds for the entire double sum, including triads with a zero
frequency. C is any nonnegative constant in the pointwise drift bound. -/
theorem paired {α C A B : ℝ} {z : ℂ} {a b : Mode → ℂ}
    (hc : 0 ≤ C)
    (hd : ∀ p q, |drift α p q| ≤ C * freq q ^ α)
    (ha : HasSum (fun k => ‖a k‖ ^ 2) A)
    (hb : HasSum (fun q => freq q ^ α * ‖b q‖) B)
    (h : HasSum (term α a b) z) :
    ‖z + z‖ ≤ C * B * A := by
  have h' := h.add ((Equiv.prodComm Mode Mode).hasSum_iff.mpr h)
  refine h'.norm_le_of_bounded (majorant_hasSum ha hb C) ?_
  rintro ⟨k,p⟩
  change ‖term α a b (k,p) + term α a b (p,k)‖ ≤ _
  rw [swap_identity]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ C * freq (-k-p) ^ α * ‖a k‖ * ‖a p‖ * ‖b (-k-p)‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hd _ _) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
    _ = C * (freq (-k-p) ^ α * ‖b (-k-p)‖) * (‖a k‖ * ‖a p‖) := by ring
    _ ≤ _ := by
      have hf : 0 ≤ freq (-k-p) := Real.sqrt_nonneg _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [sq_nonneg (‖a k‖ - ‖a p‖)]

end GsqgSingular.DriftSum
