/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyDefs
public import GsqgSingular.PVKernel
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

/-!
# Sobolev embedding uniform in the strip width

A separable Fourier weight uses the function, both first derivatives,
and the mixed second derivative. The inverse weight sums to at most
(8/δ)² by one-dimensional telescoping. Parseval contributes the
compensating δ² from the physical definition of the H⁶ norm.
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff
namespace GsqgSingular.GlobalEnergy
open LocalComparison

variable {δ : ℝ} {f : Field}

private def weight (δ : ℝ) (n : ℤ) : ℝ := 1 + (δ * (n : ℝ)) ^ 2
private def invWeight (δ : ℝ) (n : ℤ) : ℝ := (weight δ n)⁻¹

private theorem weight_pos (δ : ℝ) (n : ℤ) : 0 < weight δ n :=
  add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)

private theorem invWeight_pos (δ : ℝ) (n : ℤ) : 0 < invWeight δ n :=
  inv_pos.mpr (weight_pos _ _)

private theorem telescope_one (hδ : 0 < δ) (hu : δ ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x ^ 2)⁻¹ ≤ 4 / δ / (1 + x) - 4 / δ / (1 + (x + δ)) := by
  have h : 4 / δ / (1 + x) - 4 / δ / (1 + (x + δ)) =
      4 / ((1 + x) * (1 + (x + δ))) := by
    field_simp
    ring
  rw [h]
  field_simp
  nlinarith only [sq_nonneg (x-1), mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1 + x by positivity),
    hx, sq_nonneg x]

private theorem sum_nat (hδ : 0 < δ) (hu : δ ≤ 1) (s : Finset ℕ) :
    ∑ j ∈ s, invWeight δ j ≤ 4 / δ := by
  let a (n : ℕ) : ℝ := 4 / δ / (1 + δ * n)
  have ha (n : ℕ) : invWeight δ n ≤ a n - a (n+1) := by
    unfold invWeight weight a
    push_cast
    rw [mul_add, mul_one]
    exact telescope_one hδ hu (by positivity)
  obtain ⟨N,hN⟩ := s.exists_nat_subset_range
  apply (Finset.sum_le_sum_of_subset_of_nonneg hN
    (fun j _ _ => (invWeight_pos δ j).le)).trans
  apply (Finset.sum_le_sum (fun j _ => ha j)).trans
  rw [Finset.sum_range_sub']
  have hn : 0 ≤ a N := by unfold a; positivity
  exact (sub_le_self _ hn).trans_eq (by simp [a])

private theorem sum_int (hδ : 0 < δ) (hu : δ ≤ 1) :
    ∃ x : ℝ, HasSum (invWeight δ) x ∧ 0 ≤ x ∧ x ≤ 8 / δ := by
  let y := ∑' n : ℕ, invWeight δ n
  have hs : Summable (fun n : ℕ => invWeight δ n) :=
    summable_of_sum_le (fun _ => (invWeight_pos _ _).le) (sum_nat hδ hu)
  have hy : y ≤ 4 / δ := hs.tsum_le_of_sum_le (sum_nat hδ hu)
  have hp : HasSum (fun n : ℕ => invWeight δ (-(n:ℤ))) y :=
    hs.hasSum.congr_fun (fun n => by simp [invWeight, weight])
  have h := HasSum.of_nat_of_neg (f := invWeight δ) hs.hasSum hp
  have hnn : 0 ≤ ∑' n : ℤ, invWeight δ n := tsum_nonneg fun n => (invWeight_pos _ _).le
  rw [h.tsum_eq] at hnn
  refine ⟨_, h, hnn, ?_⟩
  change y + y - invWeight δ 0 ≤ _
  rw [show (8:ℝ) / δ = 4 / δ + 4 / δ by ring]
  exact (sub_le_self _ (invWeight_pos _ _).le).trans (add_le_add hy hy)

private theorem inverse_sum (hδ : 0 < δ) (hu : δ ≤ 1) (s : Finset Mode) :
    ∑ k ∈ s, invWeight δ k.1 * invWeight δ k.2 ≤ (8 / δ) ^ 2 := by
  obtain ⟨c,hc,h₀,h₁⟩ := sum_int hδ hu
  have h := hc.mul hc (hc.summable.mul_of_nonneg hc.summable
    (fun k => (invWeight_pos _ _).le) (fun k => (invWeight_pos _ _).le))
  have hs := h.summable.sum_le_tsum s (fun k _ => mul_nonneg
    (invWeight_pos _ _).le (invWeight_pos _ _).le)
  rw [h.tsum_eq, ← sq] at hs
  exact hs.trans (pow_le_pow_left₀ h₀ h₁ _)


def component : Bool → Mode → ℝ
  | false, k => (k.1 : ℝ)
  | true, k => (k.2 : ℝ)

theorem fourier_step (hf : SmoothPeriodic f) (δ : ℝ) (i : Bool) (k : Mode) :
    fourier (step δ i f) k = Complex.I * ((δ * component i k : ℝ) : ℂ) * fourier f k := by
  unfold step
  rw [Parseval.directional (hf.1.of_le (by simp)) hf.2]
  cases i <;> simp [component, axis]

theorem step_sq (hf : SmoothPeriodic f) (δ : ℝ) (i : Bool) (k : Mode) :
    ‖fourier (step δ i f) k‖ ^ 2 = (δ * component i k) ^ 2 * ‖fourier f k‖ ^ 2 := by
  rw [fourier_step hf, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]

private theorem weight_eq (hf : SmoothPeriodic f) (δ : ℝ) (k : Mode) :
    weight δ k.1 * weight δ k.2 * ‖fourier f k‖ ^ 2 =
      ‖fourier f k‖ ^ 2 + ‖fourier (step δ false f) k‖ ^ 2 +
      ‖fourier (step δ true f) k‖ ^ 2 +
      ‖fourier (step δ false (step δ true f)) k‖ ^ 2 := by
  rw [step_sq (step_reg hf δ true), step_sq hf, step_sq hf]
  simp only [weight, component]
  ring

private theorem partial_parseval (hf : SmoothPeriodic f) (hδ : 0 < δ)
    (s : Finset Mode) {w : Word} (hw : w.length ≤ 6) :
    ∑ k ∈ s, ‖fourier (jet δ w f) k‖ ^ 2 ≤ (δ * size δ f) ^ 2 := by
  have h := Parseval.parseval (jet_reg hf δ w).1.continuous
  have ht := h.summable.sum_le_tsum s (fun k _ => sq_nonneg _)
  rw [h.tsum_eq] at ht
  have hp : ((2 * π) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (one_le_pow₀ (by linarith [Real.two_le_pi]))
  apply ht.trans
  apply (mul_le_of_le_one_left (mass_nonneg (jet δ w f)) hp).trans
  rw [← l2_sq]
  exact pow_le_pow_left₀ (l2_nonneg _) (l2_jet_le hδ hf hw) _

private theorem weighted_sum (hf : SmoothPeriodic f) (hδ : 0 < δ)
    (s : Finset Mode) {w : Word} (hw : w.length ≤ 4) :
    ∑ k ∈ s, weight δ k.1 * weight δ k.2 * ‖fourier (jet δ w f) k‖ ^ 2 ≤
      4 * (δ * size δ f) ^ 2 := by
  simp_rw [weight_eq (jet_reg hf δ w), Finset.sum_add_distrib]
  have h₁ := partial_parseval hf hδ s (w := w) (by omega)
  have h₂ := partial_parseval hf hδ s (w := false :: w) (by simp; omega)
  have h₃ := partial_parseval hf hδ s (w := true :: w) (by simp; omega)
  have h₄ := partial_parseval hf hδ s (w := false :: true :: w) (by simp; omega)
  simp only [jet] at h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄]


theorem finite_embedding (hf : SmoothPeriodic f) (hδ : 0 < δ) (hu : δ ≤ 1)
    {w : Word} (hw : w.length ≤ 4) (s : Finset Mode) :
    ∑ k ∈ s, ‖fourier (jet δ w f) k‖ ≤ 16 * size δ f := by
  let v := jet δ w f
  let F (k : Mode) := invWeight δ k.1 * invWeight δ k.2
  let G (k : Mode) := weight δ k.1 * weight δ k.2 * ‖fourier v k‖ ^ 2
  have hF (k : Mode) (_ : k ∈ s) : 0 ≤ F k :=
    mul_nonneg (invWeight_pos _ _).le (invWeight_pos _ _).le
  have hG (k : Mode) (_ : k ∈ s) : 0 ≤ G k :=
    mul_nonneg (mul_nonneg (weight_pos _ _).le (weight_pos _ _).le) (sq_nonneg _)
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun k => ‖fourier v k‖) hF hG (by
      intro k _
      unfold F G invWeight
      have h₁ := weight_pos δ k.1
      have h₂ := weight_pos δ k.2
      field_simp
      exact le_rfl)
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (size_nonneg _ _))
  apply h.trans
  apply (mul_le_mul (inverse_sum hδ hu s) (weighted_sum hf hδ s hw)
    (Finset.sum_nonneg hG) (sq_nonneg _)).trans_eq
  field_simp
  ring

/-- Physical C⁴ control without a loss as δ tends to zero. -/
theorem embedding (hf : SmoothPeriodic f) (hδ : 0 < δ) (hu : δ ≤ 1) :
    SupBound δ 4 f (16 * size δ f) := by
  intro w hw x
  have hg := jet_reg hf δ w
  have hs := Decay.summable_norm_fourier hg
  have hm := (PV.inversion_hasSum hg x).tsum_eq
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hm]
  have hn : Summable (fun k => ‖fourier (jet δ w f) k * Synthesis.basis k x‖) := by
    simpa only [norm_mul, Synthesis.basis_norm, mul_one] using hs
  apply (norm_tsum_le_tsum_norm hn).trans
  simp only [norm_mul, Synthesis.basis_norm, mul_one]
  exact hs.tsum_le_of_sum_le (finite_embedding hf hδ hu hw)

end GsqgSingular.GlobalEnergy
