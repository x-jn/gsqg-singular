/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LadderLink
public import GsqgSingular.MovingFrame

@[expose] public section

/-!
# Width, amplitude and clock of a layer

The parent of layer i+1 has length g i t. The first strip uses a fixed
width. We use a separate g for each finite history. The formula for the
amplitude uses the terminal length of that history.
-/

noncomputable section
open Set Real
namespace GsqgSingular.LayerScale
open Scales

abbrev Lengths := ℕ → ℝ → ℝ

def width (b first : ℝ) (g : Lengths) : ℕ → ℝ → ℝ
  | 0, _ => first
  | i+1, t => w b i / g i t

def amplitude (α b first : ℝ) (g : Lengths) (i : ℕ) :=
  H b i * width b first g i (T b) ^ α

def rate (α b : ℝ) (g : Lengths) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | i+1, t => H b (i+1) * (g i t / g i (T b)) ^ α

variable {α b first : ℝ} {g : Lengths} {i n : ℕ} {t : ℝ}

@[simp] theorem width_zero (t : ℝ) : width b first g 0 t = first := rfl

@[simp] theorem amplitude_zero : amplitude α b first g 0 = first ^ α := by
  simp [amplitude]

theorem width_succ (t : ℝ) :
    width b first g (i+1) t = w b i / g i t := rfl

theorem amplitude_succ :
    amplitude α b first g (i+1) = H b (i+1) * (w b i / g i (T b)) ^ α := rfl

theorem width_pos (h : 0 < first) (hg : ∀ j < i, 0 < g j t) :
    0 < width b first g i t := by
  cases i with
  | zero => exact h
  | succ j => exact div_pos (w_pos b j) (hg j (Nat.lt_succ_self _))

theorem amplitude_pos (h : 0 < first) (hg : ∀ j < i, 0 < g j (T b)) :
    0 < amplitude α b first g i :=
  mul_pos (H_pos _ _) (Real.rpow_pos_of_pos (width_pos h hg) _)

theorem terminal (α : ℝ) (h : 0 < first) (hg : ∀ j < i, 0 < g j (T b)) :
    amplitude α b first g i * width b first g i (T b) ^ (-α) = H b i := by
  have hp := width_pos h hg (b := b)
  rw [amplitude, mul_assoc, ← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero, mul_one]

theorem clock (α : ℝ) (h : 0 < first) (hg : ∀ j < i, 0 < g j (T b))
    (ht : ∀ j < i, 0 < g j t) :
    amplitude α b first g i * width b first g i t ^ (-α) = rate α b g i t := by
  cases i with
  | zero =>
    rw [amplitude_zero, width_zero, ← Real.rpow_add h, add_neg_cancel, Real.rpow_zero, rate]
  | succ j =>
    have ht' := ht j (Nat.lt_succ_self _)
    have hg' := hg j (Nat.lt_succ_self _)
    have hw := w_pos b j
    rw [amplitude_succ, width_succ, rate, Real.rpow_neg (div_pos hw ht').le,
      mul_assoc, ← div_eq_mul_inv, ← Real.div_rpow (div_pos hw hg').le (div_pos hw ht').le,
      show w b j / g j (T b) / (w b j / g j t) = g j t / g j (T b) by field_simp]

theorem amplitude_le {c : ℝ} (hα : 0 < α)
    (hR : exp (c * L b i) ≤ g i (T b)) :
    amplitude α b first g (i+1) ≤ H b (i+1) * exp (-(α*c) * L b i) := by
  have hw : w b i ≤ 1 := exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_nonneg (L_pos b i).le _))
  have hp := exp_pos (c * L b i)
  have h := div_le_div₀ zero_le_one hw hp hR
  rw [amplitude_succ]
  apply mul_le_mul_of_nonneg_left _ (H_pos _ _).le
  apply (Real.rpow_le_rpow (div_pos (w_pos _ _) (hp.trans_le hR)).le h hα.le).trans
  rw [one_div, ← exp_neg, Real.rpow_def_of_pos (exp_pos _), log_exp]
  exact le_of_eq (congrArg exp (by ring))

theorem width_frame {M : ℝ → MovingFrame.Mat} (F : MovingFrame.Frame (T b) M)
    (he : g i = F.g) :
    width b first g (i+1) t = F.δ (w b i) t := by
  rw [width_succ, he]
  rfl

end GsqgSingular.LayerScale
