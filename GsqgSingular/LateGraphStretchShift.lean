/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphStretch
public import GsqgSingular.GraphKernelConcrete

@[expose] public section

/-!
# First variation of the localized graph potential

The singleton tuple has one product factor. Its horizontal difference
costs λd|ξ|, and the remaining polynomial of order m+1 travels with the
cutoff. Shear multiplication will cancel exactly in this comparison.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal
namespace GsqgSingular.LateGraph.Moving.Stretch
open Horizontal Horizontal.VerticalJet Horizontal.Capped GraphKernel

variable {P : Moving} {ε d : ℝ} {m : ℕ}
  (S : Stretch P) (D : KernelData ε m)

theorem raw_shift (hd : 1 ≤ d) (hs : ∀ r, D.χ r ≠ 0 → |r| ≤ d)
    (k ξ : ℝ) (u : Path P ε m) (t : P.Time) :
    A (S.lam t) (k+ξ) ((S.kernel D).atMode (k+ξ) u t - (S.kernel D).atMode k u t) ≤
      D.cost * 2^m * 8 * (d * S.lam t * |ξ| * Horizontal.P (S.lam t) ξ ^ (m+1)) *
        A (S.lam t) k (u t) := by
  let T := D.tuple (S.pos t).le (fun _ : Fin 1 => k) (fun _ => u t)
  have hh := T.shift_total hd hs (fun _ => ξ)
  simp only [shiftPrice,Fin.sum_univ_one,Fin.prod_univ_one,Fintype.card_fin,
    Nat.cast_one,one_add_one_eq_two,pow_one,Pi.add_apply] at hh
  rw [S.kernel_at,S.kernel_at]
  refine hh.trans_eq ?_
  simp only [KernelData.cost,T,KernelData.tuple,pow_succ]
  ring

def shiftCost (m : ℕ) (b d : ℝ) := S.oneCost m b * (d * S.maxScale * S.maxScale^(m+1))

theorem shiftCost_nonneg {b : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (m : ℕ) :
    0 ≤ S.shiftCost m b d := by
  have := S.nonneg
  exact mul_nonneg (S.oneCost_nonneg hb _) (by positivity)

theorem shifted (hd : 1 ≤ d) (hs : ∀ r, D.χ r ≠ 0 → |r| ≤ d) :
    (S.kernel D).ShiftBound (S.shiftCost m D.cost d) := by
  intro k ξ u t
  have hl := (S.pos t).le
  have hr := S.nonneg
  have hc := D.cost_nonneg
  have hp := P_nonneg hl ξ
  have ha := A_nonneg hl k (u t)
  have hb := S.raw_shift D hd hs k ξ u t
  have hξ : Horizontal.P (S.lam t) ξ ≤ S.maxScale * (1+|ξ|) := by
    simpa only [Horizontal.P,one_mul] using polynomial_compare S.large
      (show S.lam t ≤ S.maxScale * 1 by rw [mul_one]; exact S.upper t) ξ
  have hb' := hb.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (S.upper t)
        (zero_le_one.trans hd)) (abs_nonneg ξ))
      (pow_le_pow_left₀ hp hξ _) (by positivity) (by positivity)) (by positivity))
    (S.of_one t k (u t)) ha (by positivity))
  exact (S.to_one t (k+ξ) _).trans ((mul_le_mul_of_nonneg_left hb' (by positivity)).trans_eq
    (by unfold shiftCost oneCost; rw [mul_pow]; ring))

variable {χ : ℝ → ℝ}
def finiteKernel (h : Window χ) (d : ℝ) : KernelData ε m :=
  {D with
    χ := fun r => χ (r/d)
    cutoff := (h.smooth.continuous.comp (continuous_id.div_const d)).measurable
    bound := fun _ => h.bound _}

theorem finite_close (h : Window χ) (hd : 0 < d) :
    (S.kernel (finiteKernel D h d)).Close (S.kernel D.full)
      (S.oneCost m (D.cutoffCost (d/2))) :=
  S.close (finiteKernel D h d) (half_pos hd) (h.scaled_one hd) (fun _ => h.range _)

theorem finite_shift (h : Window χ) (hd : 1 ≤ d) :
    (S.kernel (finiteKernel D h d)).ShiftBound (S.shiftCost m D.cost d) := by
  apply S.shifted (finiteKernel D h d) hd
  intro r hr
  by_contra! he
  apply hr
  apply h.zero
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le hd),one_le_div (zero_lt_one.trans_le hd)]
  exact he.le

end GsqgSingular.LateGraph.Moving.Stretch
