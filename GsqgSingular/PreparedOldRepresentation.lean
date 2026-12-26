/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldStable

@[expose] public section

/-!
# A simultaneous finite synthesis for all spatial derivatives

The set of indices depends on the lower frequency bound. It is
independent of the time, of the old field and of the derivative.
The frequencies in the multipliers are physical and those in the
phase use the coordinate x = λX.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff
namespace GsqgSingular.PreparedOld
open Causal.Exterior Horizontal PacketBudget

variable {α C C₀ H lo l lam : ℝ}

def indices (α C C₀ H l lo : ℝ) :=
  modes (cutoff α C C₀ l) (spacing H l lo)

def synth (C H lo lam : ℝ) (P : Input α C₀ l) (i j : ℕ) (X Y : ℝ) :=
  ∑ n ∈ indices α C C₀ H l lo, (((lam*(grid H l).freq n : ℝ):ℂ)*Complex.I)^i *
    iteratedDeriv j (coeff C H lam P n) Y * Capped.phase (grid H l) n (lam * X)

theorem reconstruct (ha : 1 < α) (hC₀ : 1 ≤ C₀) (hR : 2 ≤ boxSize α l)
    (hN : 3 ≤ degree C l) (hΞ : 0 < cutoff α C C₀ l) (H : ℝ)
    (hlo : 0 < lo) (hmin : lo ≤ lam) (P : Input α C₀ l) (i j : ℕ) (X Y : ℝ) :
    (mixed i j (stream C H lam P) (X,Y) : ℂ) = synth C H lo lam P i j X Y := by
  have hl := hlo.trans_le hmin
  have h := input_data ha hC₀ hR hN P
  have hh : 0 < spacing H l lam := div_pos hl (cells_pos H l)
  let u (n : ℤ) := row C H lam P n i j Y * phase (spacing H l lam) n X
  have hs : HasSum u (mixed i j (stream C H lam P) (X,Y) : ℂ) :=
    plane_mixed_hasSum (φ:=potential P) h.slice hΞ hh i j X Y
  have ht (n : ℤ) (hn : n ∉ indices α C C₀ H l lo) : u n = 0 := by
    have hz : 2*cutoff α C C₀ l ≤ |spacing H l lam*n| :=
      (not_le.mp fun he => hn (mem_modes (div_pos hlo (cells_pos H l))
        (div_le_div_of_nonneg_right hmin (cells_pos H l).le) he)).le
    unfold u row
    rw [mixedHat_zero hΞ hz,zero_mul]
  rw [← hs.tsum_eq,tsum_eq_sum ht,synth]
  apply Finset.sum_congr rfl
  intro n _
  have he := graph_phase (grid H l) hl n (lam*X)
  rw [mul_div_cancel_left₀ _ hl.ne'] at he
  unfold u
  rw [row_apply]
  rw [show phase (spacing H l lam) n X = _ from he]

theorem exact_jets (ha : 1 < α) (hu : α < 2) (hC : 0 < C) (hC₀ : 1 ≤ C₀) (H : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ (lo lam : ℝ), 0 < lo → lo ≤ lam →
      ∀ P : Input α C₀ l, ∀ w : List Bool, ∀ X Y : ℝ,
        ((ambient w (speed C H lam P) (X,Y)).1 : ℂ) =
          -synth C H lo lam P (w.count false) (w.count true + 1) X Y ∧
        ((ambient w (speed C H lam P) (X,Y)).2 : ℂ) =
          synth C H lo lam P (w.count false + 1) (w.count true) X Y := by
  filter_upwards [scale_choice ha hu (le_refl (0:ℝ)) hC
    (zero_lt_one.trans_le (const_ge hC₀)) 0] with l hs lo lam hlo hmin P w X Y
  have hΞ : 0 < cutoff α C C₀ l := hs.2.2.1.pos
  have hp : ContDiff ℝ ∞ (stream C H lam P) :=
    plane_smooth hΞ (div_pos (hlo.trans_le hmin) (cells_pos H l)) _ _
  have he := reconstruct (C:=C) ha hC₀ hs.1 hs.2.1 hΞ H hlo hmin P
  simp only [speed,ambient_stream hp,Complex.ofReal_neg,he,and_self]

end GsqgSingular.PreparedOld
