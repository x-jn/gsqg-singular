module

public import GsqgSingular.HyperplaneWaveScale

@[expose] public section

/-!
# Error bounds on the double window and the two principal intervals

The transported error from the left end of the double window is
exponentially small at the usual junction. This gives a uniform
energy bound already on the early interval.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a d e Q T B R η : ℝ} {ρ : ℝ → ℝ} {x : E} {X : ℝ → E}

/-- Keep the estimate on the full double window for subsequent derivative
estimates on arbitrary compact subintervals. -/
structure WaveBounds (a d e Q T : ℝ) (ρ : ℝ → ℝ) (x : E) (X : ℝ → E) : Prop where
  initial_window : ∀ r ∈ Icc a d, ‖X r‖ ≤ 2 * T * ‖x‖ * ρ d
  double : ∀ r ∈ Icc d 0, ‖X r - ρ r • x‖ ≤
    Q ^ (-(1/3):ℝ) / 2 * ‖x‖ * ρ r + 2 * T * ‖x‖ * ρ d
  early : ∀ r ∈ Icc a e, ‖X r‖ ≤ 2 * ‖x‖ * ρ e
  late : ∀ r ∈ Icc e 0, ‖X r - ρ r • x‖ ≤ Q ^ (-(1/3):ℝ) * ‖x‖ * ρ r

theorem combine_wave (hQ : 1 ≤ Q) (hρ : ∀ r, 0 < ρ r) (hm : Monotone ρ)
    (he : e ∈ Icc d 0) (hb : 0 ≤ B) (hr : 0 ≤ R) (hT : B + R * (B+1) ≤ T)
    (hη : η ≤ Q ^ (-(1/3):ℝ) / 2)
    (ht : ∀ r, e ≤ r → 2 * T * ρ d ≤ Q ^ (-(1/3):ℝ) / 2 * ρ r)
    (hI : ∀ r ∈ Icc a d, ‖X r‖ ≤ 2 * B * ‖x‖ * ρ d)
    (hJ : ∀ r ∈ Icc d 0, ‖X r - ρ r • x‖ ≤
      η * ‖x‖ * ρ r + 2 * R * (B+1) * ‖x‖ * ρ d) :
    WaveBounds a d e Q T ρ x X := by
  let δ := Q ^ (-(1/3):ℝ) / 2
  have hδ' : δ ≤ 1/2 := by
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    exact Real.rpow_le_one_of_one_le_of_nonpos hQ (by norm_num)
  have h₀ : B ≤ T := (le_add_of_nonneg_right (mul_nonneg hr (add_nonneg hb zero_le_one))).trans hT
  have h₁ : R * (B + 1) ≤ T := (le_add_of_nonneg_left hb).trans hT
  have h₂ (r : ℝ) (hr : e ≤ r) : 2 * T * ‖x‖ * ρ d ≤ δ * ‖x‖ * ρ r := by
    rw [mul_right_comm (2*T),mul_right_comm δ]
    exact mul_le_mul_of_nonneg_right (ht _ hr) (norm_nonneg _)
  have h₃ : 2 * T * ‖x‖ * ρ d ≤ 1/2 * ‖x‖ * ρ e :=
    (h₂ e le_rfl).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hδ' (norm_nonneg _)) (hρ e).le)
  have hw (r : ℝ) (hr : r ∈ Icc a d) : ‖X r‖ ≤ 2 * T * ‖x‖ * ρ d :=
    (hI _ hr).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₀ zero_le_two) (norm_nonneg _)) (hρ d).le)
  have hv (r : ℝ) (hr : r ∈ Icc d 0) :
      ‖X r - ρ r • x‖ ≤ δ * ‖x‖ * ρ r + 2 * T * ‖x‖ * ρ d := by
    refine (hJ _ hr).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη
        (norm_nonneg _)) (hρ r).le
    · rw [mul_assoc 2 R]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₁ zero_le_two) (norm_nonneg _)) (hρ d).le
  refine ⟨hw,hv,?_,?_⟩
  · intro r hr
    have hn := mul_nonneg (norm_nonneg x) (hρ e).le
    rcases le_total r d with h | h
    · exact (hw _ ⟨hr.1,h⟩).trans (h₃.trans (by linarith only [hn]))
    have hp := hv r ⟨h,hr.2.trans he.2⟩
    have hle : δ * ‖x‖ * ρ r ≤ 1/2 * ‖x‖ * ρ e :=
      mul_le_mul (mul_le_mul_of_nonneg_right hδ' (norm_nonneg _)) (hm hr.2)
        (hρ r).le (by positivity)
    have hnorm : ‖ρ r • x‖ ≤ ‖x‖ * ρ e := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hρ _),mul_comm]
      exact mul_le_mul_of_nonneg_left (hm hr.2) (norm_nonneg _)
    exact (norm_le_norm_sub_add _ (ρ r • x)).trans
      (by linarith only [hp,hle,h₃,hnorm])
  · intro r hr
    have hp := hv r (Icc_subset_Icc_left he.1 hr)
    have ht' := h₂ r hr.1
    unfold δ at hp ht'
    linarith only [hp,ht']

end GsqgSingular.Hyperplane
