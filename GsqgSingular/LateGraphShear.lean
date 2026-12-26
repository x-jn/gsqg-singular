/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphStretchShift
public import GsqgSingular.Horizontal.Product
public import GsqgSingular.PropagatorGenerator

@[expose] public section

/-!
# The horizontal multiplier with the moving shear

A vertical multiplier of frequency zero is subtracted from both
kernels, and it commutes with each translated cutoff. The constants
for their difference and frequency increment are therefore unchanged.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Set
open scoped ENNReal
namespace GsqgSingular.LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped

variable {P : Moving} {ε d α : ℝ} {m : ℕ}
  {φ : ℝ → ℝ} {E : Set ℝ} [CompactSpace E]

def vertical (v : C(P.Time,Jet E m)) : Diagonal P E m where
  atMode _ :=
    { toFun := pathProd v
      map_add' := fun u w => ContinuousMap.ext fun t =>
        map_add (prodCLM E m (v t)) (u t) (w t)
      map_smul' := fun r u => ContinuousMap.ext fun t =>
        map_smul (prodCLM E m (v t)) r (u t) }
  cost := (2^(m+1)-1) * ‖v‖
  nonneg := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m+1))) (norm_nonneg _)
  bound k u t := by
    have h := A_prod zero_le_one 0 k (v t) (u t)
    rw [zero_add,A_zero_freq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (v.norm_coe_le_norm t) (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m+1))))
      (A_nonneg zero_le_one ..))

def shear (w : Propagator.StripProfile α ε φ) (m : ℕ) (B : C(P.Time,ℝ)) :
    C(P.Time,Jet (domain ε) m) :=
  ⟨fun t => (B t:ℂ) • w.heightJet m,
    (Complex.continuous_ofReal.comp B.continuous).smul continuous_const⟩

theorem shear_norm (w : Propagator.StripProfile α ε φ) (m : ℕ) (B : C(P.Time,ℝ)) :
    ‖shear w m B‖ ≤ ‖B‖ * ‖w.heightJet m‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖(B t:ℂ) • w.heightJet m‖ ≤ _
  rw [norm_smul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (B.norm_coe_le_norm t) (norm_nonneg _)

theorem shear_apply (w : Propagator.StripProfile α ε φ) (m : ℕ)
    (B : C(P.Time,ℝ)) (t : P.Time) (y : domain ε) :
    coord _ m 0 (shear w m B t) y = ((B t * y:ℝ) : ℂ) := by
  change coord _ m 0 ((B t:ℂ) • w.heightJet m) y = _
  rw [Propagator.StripProfile.heightJet,map_smul,smul_apply,coord_ofContDiffOn,
    Fin.val_zero,iteratedDerivWithin_zero,smul_eq_mul,Complex.ofReal_mul]
  rfl

namespace Stretch
variable (S : Stretch P) (D : KernelData ε m) (b : Path P ε m)

def operator := (S.kernel D).minus (vertical b)

theorem operator_at (k : ℝ) (u : Path P ε m) (t : P.Time) :
    (S.operator D b).atMode k u t =
      (S.kernel D).atMode k u t - prodCLM _ m (b t) (u t) := rfl

theorem operator_bound (G : Grid) (K : ℝ) :
    ‖(S.operator D b).act G K‖ ≤
      S.oneCost m D.cost + (2^(m+1)-1) * ‖b‖ :=
  (S.operator D b).norm_act G K

theorem operator_cost :
    (S.operator D b).cost = S.oneCost m D.cost + (2^(m+1)-1) * ‖b‖ := rfl

theorem operator_close {χ : ℝ → ℝ} (h : GraphKernel.Window χ) (hd : 0 < d) :
    (S.operator (finiteKernel D h d) b).Close (S.operator D.full b)
      (S.oneCost m (D.cutoffCost (d/2))) := by
  intro k u t
  rw [S.operator_at,S.operator_at,sub_sub_sub_cancel_right]
  exact S.finite_close D h hd k u t

theorem operator_shift {χ : ℝ → ℝ} (h : GraphKernel.Window χ) (hd : 1 ≤ d) :
    (S.operator (finiteKernel D h d) b).ShiftBound (S.shiftCost m D.cost d) :=
  Diagonal.minus_shift _ _ (S.finite_shift D h hd) (fun _ _ => rfl)

end Stretch
end GsqgSingular.LateGraph.Moving
