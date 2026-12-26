/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.ActualEnergy

@[expose] public section

/-!
# A uniform two-moment majorant from five spatial derivatives

The lattice sum uses three powers of decay in two dimensions. Losing
a fourth power would require a sixth spatial derivative of the graph.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set MeasureTheory
open scoped Real ContDiff

variable {f : Field} {n : ℕ} {B : ℝ}

def massBound (B : ℝ) := ((2*π)^2)⁻¹ * ∫ _ : Point in cell, B

theorem mass_bound (hf : Continuous f) (hb : ∀ z ∈ cell, ‖f z‖ ≤ B) (k : Mode) :
    ‖fourier f k‖ ≤ massBound B := by
  refine (Decay.norm_fourier_le _ _).trans ?_
  rw [Decay.envelope,massBound]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact setIntegral_mono_on
    (hf.norm.continuousOn.integrableOn_compact isCompact_Icc)
    (continuousOn_const.integrableOn_compact isCompact_Icc) measurableSet_Icc hb

theorem step_smooth (hf : ContDiff ℝ (n+1 : ℕ) f) (v : Point) :
    ContDiff ℝ n (fun z => fderiv ℝ f z v) :=
  (hf.fderiv_right (m := n) (by simp)).clm_apply contDiff_const

theorem step_bound (hf : ContDiff ℝ (n+1 : ℕ) f)
    (hb : ∀ i ≤ n+1, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ B)
    (v : Point) (hv : ‖v‖ = 1) (i : ℕ) (hi : i ≤ n) (z : Point) :
    ‖iteratedFDeriv ℝ i (fun z => fderiv ℝ f z v) z‖ ≤ B := by
  have H := norm_iteratedFDeriv_clm_apply_const (n := i) (x := z) (c := v)
    (hf.fderiv_right (m := n) (by simp)).contDiffAt (by exact_mod_cast hi)
  rw [norm_iteratedFDeriv_fderiv,hv,one_mul] at H
  exact H.trans (hb (i+1) (by omega) z)

theorem decay (hf : ContDiff ℝ n f) (hp : Periodic f)
    (hb : ∀ i ≤ n, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ B) (k : Mode) :
    Decay.weight k ^ n * ‖fourier f k‖ ≤ 3^n * massBound B := by
  induction n generalizing f with
  | zero =>
    simp only [pow_zero,one_mul]
    exact mass_bound hf.continuous (fun z _ => by
      simpa only [norm_iteratedFDeriv_zero] using hb 0 le_rfl z) _
  | succ n ih =>
    have hd (v : Point) (hv : ‖v‖ = 1) := ih (step_smooth hf v)
      (fun x k => by rw [Quotient.periodic_fderiv hp])
      (step_bound hf hb v hv)
    have hc : ContDiff ℝ 1 f := hf.of_le (by simp)
    have h := add_le_add (add_le_add
      (ih (hf.of_le (by exact_mod_cast Nat.le_succ n)) hp
        (fun i h => hb i (h.trans (Nat.le_succ n))))
      (hd (1,0) (by simp [Prod.norm_def]))) (hd (0,1) (by simp [Prod.norm_def]))
    rw [FourierDeriv.fourier_fst hc hp,FourierDeriv.fourier_snd hc hp] at h
    simp only [norm_mul, Complex.norm_I, Complex.norm_intCast, one_mul] at h
    rw [pow_succ,pow_succ]
    unfold Decay.weight at h ⊢
    convert h using 1 <;> ring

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

theorem summable_three : Summable (fun k : Mode => 1 / Decay.weight k ^ 3) := by
  have h := plane (p := (3:ℝ)/2) (by norm_num)
  refine h.congr (fun k => ?_)
  rw [← Real.rpow_two,← Real.rpow_mul (Decay.weight_pos k).le,
    show (2:ℝ)*(3/2) = (↑(3:ℕ) : ℝ) by norm_num,Real.rpow_natCast]

def major (n : ℕ) (B : ℝ) (k : Mode) := 3^(n+3) * massBound B * (1 / Decay.weight k ^ 3)

theorem summable_major (n : ℕ) (B : ℝ) : Summable (major n B) :=
  summable_three.mul_left _

theorem moment_major (hf : ContDiff ℝ (n+3 : ℕ) f) (hp : Periodic f)
    (hb : ∀ i ≤ n+3, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ B) (k : Mode) :
    Decay.weight k ^ n * ‖fourier f k‖ ≤ major n B k := by
  rw [major,← mul_div_assoc,mul_one,le_div_iff₀ (pow_pos (Decay.weight_pos k) _)]
  exact le_trans (le_of_eq (by rw [mul_right_comm,← pow_add])) (decay hf hp hb k)

theorem norm_major (hf : ContDiff ℝ (n+3 : ℕ) f) (hp : Periodic f)
    (hb : ∀ i ≤ n+3, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ B) (k : Mode) :
    ‖fourier f k‖ ≤ major n B k :=
  (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (Decay.one_le_weight k))).trans
    (moment_major hf hp hb k)

theorem moment_summable (hf : ContDiff ℝ (n+3 : ℕ) f) (hp : Periodic f)
    (hb : ∀ i ≤ n+3, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ B) :
    Summable (fun k => Decay.weight k ^ n * ‖fourier f k‖) :=
  (summable_major n B).of_nonneg_of_le (fun k =>
    mul_nonneg (pow_nonneg (Decay.weight_pos k).le _) (norm_nonneg _))
      (moment_major hf hp hb)

end GsqgSingular.FirstProfile
