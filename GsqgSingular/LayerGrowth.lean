/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LayerScale
public import GsqgSingular.ScalesLimit

@[expose] public section

/-!
# Bounds on the stretch before the next wave starts

For a fixed shorter time, all sufficiently late layers are still in the
triangular part of their evolution. The estimate below is uniform in the
finite level and all admissible choices of lengths.
-/

noncomputable section
open Set Real Filter
open scoped Topology
namespace GsqgSingular.LayerScale
open Scales

/-- A finite row. Length i (numbered from zero) determines the width
of strip i+1. None of the quantities with index larger than n are used. -/
structure Growth (b c C : ℝ) (n : ℕ) (g : Lengths) : Prop where
  initial : ∀ i ≤ n, g i 0 = 1
  terminal : ∀ i ≤ n, g i (T b) ∈ Icc (exp (c * L b i)) (exp (C * L b i))
  ratio : ∀ i ≤ n, ∀ s t, 0 ≤ s → s ≤ t → t ≤ T b → g i s ≤ 2 * g i t
  prior : ∀ i, i+1 ≤ n → ∀ t ∈ Icc 0 (T b),
    C * (L b (i+1)^41 / H b (i+1)) ≤ T b - t → g (i+1) t ≤ 2 * g i t

variable {b c C first : ℝ} {n i : ℕ} {g : Lengths} {t : ℝ}

theorem Growth.pos (h : Growth b c C n g) (hi : i ≤ n)
    (ht : t ∈ Icc 0 (T b)) : 0 < g i t := by
  linarith only [h.initial i hi, h.ratio i hi 0 t le_rfl ht.1 ht.2]

theorem Growth.upper (h : Growth b c C n g) (hi : i ≤ n)
    (ht : t ∈ Icc 0 (T b)) : g i t ≤ 2 * exp (C * L b i) :=
  (h.ratio i hi t (T b) ht.1 ht.2 le_rfl).trans
    (mul_le_mul_of_nonneg_left (h.terminal i hi).2 (by norm_num))

theorem Growth.width (h : Growth b c C n g) (hf : 0 < first) (hi : i ≤ n)
    (ht : t ∈ Icc 0 (T b)) : 0 < LayerScale.width b first g i t :=
  width_pos hf (fun _ hj => h.pos (hj.le.trans hi) ht)

theorem Growth.rate_terminal (h : Growth b c C n g) (α : ℝ)
    (hf : 0 < first) (hi : i ≤ n) :
    amplitude α b first g i * LayerScale.width b first g i (T b) ^ (-α) = H b i :=
  LayerScale.terminal α hf (fun _ hj =>
    h.pos (hj.le.trans hi) (right_mem_Icc.mpr (T_pos b).le))

theorem Growth.initial_width (h : Growth b c C n g) (hi : i ≤ n) :
    LayerScale.width b first g (i+1) 0 = w b i := by
  rw [width_succ, h.initial _ hi, div_one]

/-- The exponent 4/5 here is strictly smaller than one.
The bound for the finitely many exceptions is paid only in K. -/
theorem short_stretch {u : ℝ} (hb : 0 < b) (hC : 0 < C) (hu : u < T b) :
    ∃ K > 0, ∀ n g, Growth b c C n g → ∀ i ≤ n, ∀ t ∈ Icc 0 u,
        g i t ≤ K * exp (C * L b i ^ (4/5 : ℝ)) := by
  have ht := (tendsto_pow_div_H hb 41).const_mul C
  rw [mul_zero] at ht
  obtain ⟨m, hm⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (sub_pos.mpr hu)))
  let K := 4 + 2 * exp (C * L b m)
  have hK : 4 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K, by linarith, fun n g hg i hi t ht' => ?_⟩
  have htT : t ∈ Icc 0 (T b) := ⟨ht'.1, ht'.2.trans hu.le⟩
  rcases le_or_gt i m with him|him
  · have hl := (L_strictMono hb).monotone him
    have h₁ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl hC.le)
    have h₂ : 1 ≤ exp (C * L b i ^ (4/5 : ℝ)) :=
      one_le_exp (mul_nonneg hC.le (Real.rpow_nonneg (L_pos b i).le _))
    apply (hg.upper hi htT).trans
    apply le_trans _ (le_mul_of_one_le_right (by linarith : 0 ≤ K) h₂)
    unfold K
    linarith
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hs : C * (L b (j+1)^41 / H b (j+1)) ≤ T b - t :=
      (le_of_lt (hm (j+1) him.le)).trans (sub_le_sub_left ht'.2 _)
    have e : L b (j+1) ^ (4/5 : ℝ) = L b j := by
      rw [L_succ, ← Real.rpow_mul (L_pos _ _).le]
      norm_num
    rw [e]
    apply (hg.prior j hi t htT hs).trans
    have h₁ := hg.upper (by omega : j ≤ n) htT
    linarith only [h₁, mul_le_mul_of_nonneg_right hK (exp_pos (C * L b j)).le]

end GsqgSingular.LayerScale
