/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetMaskPower
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# The cutoff derivative and finite differences in the lattice norm

Multiplication by the physical frequency is a derivation of the
absolutely convergent convolution algebra. The reciprocal transition
width in the differentiated window therefore occurs only once,
including for arbitrarily large convolution powers.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal.Capped
variable {G : Grid} {a : ℕ} {K ρ B δ : ℝ} {C D : ℤ → ℂ}

def freqWindow (G : Grid) (C : ℤ → ℂ) (k : ℤ) := (G.freq k:ℂ) * C k

theorem freqWindow_cost (G : Grid) (a : ℕ) (K ρ : ℝ) (C : ℤ → ℂ) (k : ℤ) :
    windowCost G a K ρ (freqWindow G C) k =
      |G.freq k| * windowCost G a K ρ C k := by
  rw [windowCost,windowCost,freqWindow,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  ring

theorem freqWindow_product (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hc : Summable (windowCost G a K ρ C)) (hd : Summable (windowCost G a K ρ D))
    (hc' : Summable (windowCost G a K ρ (freqWindow G C)))
    (hd' : Summable (windowCost G a K ρ (freqWindow G D))) :
    freqWindow G (maskProduct C D) =
      maskProduct (freqWindow G C) D + maskProduct C (freqWindow G D) := by
  ext1 n
  have ha := ((maskProduct_cost hK hρ hc' hd).1 n).of_norm
  have hb := ((maskProduct_cost hK hρ hc hd').1 n).of_norm
  change (G.freq n:ℂ) * (∑' k, C k * D (n-k)) =
    (∑' k, freqWindow G C k * D (n-k)) + ∑' k, C k * freqWindow G D (n-k)
  rw [← ha.tsum_add hb,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have he : G.freq n = G.freq k + G.freq (n-k) := by
    rw [← G.freq_add,add_comm,sub_add_cancel]
  rw [he,freqWindow,freqWindow,Complex.ofReal_add]
  ring

theorem windowCost_add (hc : Summable (windowCost G a K ρ C))
    (hd : Summable (windowCost G a K ρ D)) :
    Summable (windowCost G a K ρ (C + D)) ∧
    ∑' n, windowCost G a K ρ (C + D) n ≤
      (∑' n, windowCost G a K ρ C n) + ∑' n, windowCost G a K ρ D n := by
  have h (n : ℤ) : windowCost G a K ρ (C+D) n ≤
      windowCost G a K ρ C n + windowCost G a K ρ D n := by
    unfold windowCost
    rw [Pi.add_apply,← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (gridWeight_pos G a K ρ n).le
  have hs := Summable.of_nonneg_of_le (windowCost_nonneg _ _ _ _ _) h (hc.add hd)
  exact ⟨hs,(hs.tsum_le_tsum h (hc.add hd)).trans_eq (hc.tsum_add hd)⟩

theorem maskPower_freq (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hc : Summable (windowCost G a K ρ C)) (hb : ∑' k, windowCost G a K ρ C k ≤ B)
    (hc' : Summable (windowCost G a K ρ (freqWindow G C)))
    (hb' : ∑' k, windowCost G a K ρ (freqWindow G C) k ≤ B*δ) (j : ℕ) :
    Summable (windowCost G a K ρ (freqWindow G (maskPower C j))) ∧
    ∑' k, windowCost G a K ρ (freqWindow G (maskPower C j)) k ≤ (j:ℝ)*B^j*δ := by
  have h₀ : 0 ≤ ∑' k, windowCost G a K ρ C k :=
    tsum_nonneg (windowCost_nonneg _ _ _ _ _)
  have h₁ : 0 ≤ ∑' k, windowCost G a K ρ (freqWindow G C) k :=
    tsum_nonneg (windowCost_nonneg _ _ _ _ _)
  have hB := h₀.trans hb
  induction j with
  | zero =>
    have hz : windowCost G a K ρ (freqWindow G (maskPower C 0)) = 0 := by
      ext1 k
      by_cases h : k = 0
      · simp [h,windowCost,freqWindow]
      · simp [h,windowCost,freqWindow,maskPower]
    simp [hz]
    exact summable_zero
  | succ j ih =>
    have hh := maskPower_cost hK hρ hc hb j
    have hv := (maskProduct_cost hK hρ ih.1 hc).2
    have hw := (maskProduct_cost hK hρ hh.1 hc').2
    rw [maskPower,freqWindow_product hK hρ hh.1 hc ih.1 hc']
    have hs := windowCost_add hv.1 hw.1
    refine ⟨hs.1,(hs.2.trans (add_le_add
      (hv.2.trans (mul_le_mul ih.2 hb h₀ (by positivity)))
      (hw.2.trans (mul_le_mul hh.2 hb' h₁ (pow_nonneg hB _))))).trans_eq ?_⟩
    rw [Nat.cast_succ,pow_succ]
    ring

def translatedDifference (G : Grid) (C : ℤ → ℂ) (z : ℝ) (n : ℤ) :=
  (GraphKernel.phase (-(G.freq n*z)) - 1) * C n

theorem translated_cost (G : Grid) (a : ℕ) (K ρ : ℝ) (C : ℤ → ℂ) (z : ℝ) (n : ℤ) :
    windowCost G a K ρ (translatedDifference G C z) n ≤
      |z| * windowCost G a K ρ (freqWindow G C) n := by
  have he : ‖GraphKernel.phase (-(G.freq n*z)) - 1‖ ≤ |G.freq n| * |z| := by
    unfold GraphKernel.phase
    rw [mul_comm _ Complex.I]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
    rw [Real.norm_eq_abs,abs_neg,abs_mul]
  rw [freqWindow_cost,windowCost,windowCost,translatedDifference,norm_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (norm_nonneg _))
    (gridWeight_pos _ _ _ _ _).le).trans_eq ?_
  ring

theorem maskPower_difference (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hc : Summable (windowCost G a K ρ C)) (hb : ∑' k, windowCost G a K ρ C k ≤ B)
    (hc' : Summable (windowCost G a K ρ (freqWindow G C)))
    (hb' : ∑' k, windowCost G a K ρ (freqWindow G C) k ≤ B*δ) (j : ℕ) (z : ℝ) :
    let F := translatedDifference G (maskPower C j) z
    Summable (windowCost G a K ρ F) ∧
    ∑' k, windowCost G a K ρ F k ≤ |z| * ((j:ℝ)*B^j*δ) := by
  intro F
  have hh := maskPower_freq hK hρ hδ hc hb hc' hb' j
  have h := translated_cost G a K ρ (maskPower C j) z
  have hcst := hh.1.mul_left |z|
  have hs := Summable.of_nonneg_of_le (windowCost_nonneg _ _ _ _ _) h hcst
  refine ⟨hs,(hs.tsum_le_tsum h hcst).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hh.2 (abs_nonneg _)

theorem maskPower_difference_synth (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hc : Summable (windowCost G a K ρ C)) {η : ℝ → ℂ}
    (hη : ∀ x, expansion G C x = η x) (j : ℕ) (z x : ℝ) :
    HasSum (fun n => GraphKernel.phase (G.freq n*x) *
      translatedDifference G (maskPower C j) z n) (η (x-z)^j - η x^j) := by
  refine ((maskPower_series hK hρ hc hη j (x-z)).sub
    (maskPower_series hK hρ hc hη j x)).congr_fun fun n => ?_
  have he : GraphKernel.phase (G.freq n*(x-z)) =
      GraphKernel.phase (G.freq n*x) * GraphKernel.phase (-(G.freq n*z)) := by
    unfold GraphKernel.phase
    rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add,mul_sub,sub_eq_add_neg]
  rw [he,translatedDifference]
  ring

/-- The horizontal-weight cost of extracting one cutoff in the finite-range
potential. Keeping the full factor `|r|` allows that input to supply the
first-order vanishing needed at the singular diagonal. -/
theorem cutoff_translate {lam Δ : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hΔ : 0 < Δ) (hlam : 0 ≤ lam)
    (hc : Summable (windowCost G a K ρ C)) (hb : ∑' k, windowCost G a K ρ C k ≤ B)
    (hc' : Summable (windowCost G a K ρ (freqWindow G C)))
    (hb' : ∑' k, windowCost G a K ρ (freqWindow G C) k ≤ B/Δ)
    {η : ℝ → ℂ} (hη : ∀ x, expansion G C x = η x) (j : ℕ) (r : ℝ) :
    let F := translatedDifference G (maskPower C j) (lam*r)
    (∀ x, HasSum (fun n => GraphKernel.phase (G.freq n*x) * F n)
      (η (x-lam*r)^j - η x^j)) ∧
    Summable (windowCost G a K ρ F) ∧
    ∑' k, windowCost G a K ρ F k ≤ (2*B)^j * lam * |r| / Δ := by
  intro F
  rw [div_eq_mul_inv] at hb'
  obtain ⟨hs,ht⟩ := maskPower_difference hK hρ (inv_pos.mpr hΔ).le hc hb hc' hb' j (lam*r)
  have hB : 0 ≤ B := (tsum_nonneg (windowCost_nonneg _ _ _ _ _)).trans hb
  have hj : (j:ℝ) ≤ 2^j := by exact_mod_cast j.lt_two_pow_self.le
  refine ⟨maskPower_difference_synth hK hρ hc hη j (lam*r),hs,ht.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hj (pow_nonneg hB j)) (inv_pos.mpr hΔ).le)
    (abs_nonneg _)).trans_eq ?_
  rw [abs_mul,abs_of_nonneg hlam,mul_pow,div_eq_mul_inv]
  ring

end GsqgSingular.PacketBudget
