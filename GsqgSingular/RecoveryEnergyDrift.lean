/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyKernel
public import GsqgSingular.RecoveryEnergyExterior

@[expose] public section

/-!
# Moving coordinates of the complete physical residual

The two younger terms are kept separate until after rescaling. The first
is the prescribed outer field, the second the compact velocity of all
strictly younger layers.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

namespace Geometry
open MovingFrame PV.Convolution

variable {α b c C first B S t β m D δ d a : ℝ} {n i : ℕ} {Ω : ℕ → Window}
  {z : Trials Ω α b first c C} {y : ℕ → Stage b} {hα : 1 < α} {hu : α < 2}
  {M : Mat} {e : Point} {q g : Field} {X : Point → Point}

theorem matrix_zero_apply (p : Point) : (0 : Mat) p = 0 := rfl

theorem scaled_sum (hα : 1 < α) (hu : α < 2) (hδ : 0 < δ)
    (hd : 0 < d) (he : dot e e = 1) (hq : SmoothPeriodic q) (hg : SmoothPeriodic g) :
    let K := squareVelocity α (δ*d) (transpose e)
    let K' := squareVelocity α d (ContinuousLinearMap.id ℝ Point)
    OldField.scaled δ e M (X + a • K q + K g) =
      OldField.scaled δ e M X +
      GlobalEnergy.factor α a δ • K' (GlobalEnergy.frame δ (rotation e) q) +
      δ^(-α) • K' (GlobalEnergy.frame δ (rotation e) g) := by
  intro K K'
  have h₁ : OldField.scaled δ e 0 (K q) =
      δ^(-α) • K' (GlobalEnergy.frame δ (rotation e) q) :=
    OldField.scaled_square hα hu hδ hd he (hq.1.of_le (by simp))
  have h₂ : OldField.scaled δ e 0 (K g) =
      δ^(-α) • K' (GlobalEnergy.frame δ (rotation e) g) :=
    OldField.scaled_square hα hu hδ hd he (hg.1.of_le (by simp))
  rw [GlobalEnergy.factor,mul_smul,← h₁,← h₂]
  funext x
  simp only [OldField.scaled,Pi.add_apply,Pi.smul_apply,matrix_zero_apply,
    sub_zero,map_sub,map_add,map_smul]
  abel


def pulled (y : ℕ → Stage b) (i : ℕ) (t : ℝ) (f : Field) :=
  GlobalEnergy.frame ((y i).F.δ (w b i) t) (rotation ((y i).F.e t)) f

def localRate (α : ℝ) (y : ℕ → Stage b) (i : ℕ) (t : ℝ) (a : ℝ) :=
  GlobalEnergy.factor α a ((y i).F.δ (w b i) t)

def youngForce (hα : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (i : ℕ) (t : ℝ) :=
  ((y i).F.δ (w b i) t)^(-α) • packetVelocity α b i
    (pulled y i t (TrialYoung.younger hα hu.le B n z (i+1) t))

theorem residual_eq (hp : physical hα hu n B z S) (hS : S ≤ T b)
    (hi : i+1 ≤ n) (ht : t ∈ Icc 0 S) (hf : 0 < first) (y : ℕ → Stage b) :
    (y i).F.residual (w b i) (Clock.physicalVelocity hα hu.le B (datum n z)) t =
      TrialYoung.outer hα hu B n i (localCut α b i) z (y i) t +
      localRate α y i t (Schauder.amplitude z (i+1)) •
        packetVelocity α b i (pulled y i t (strip hα hu.le B (T_pos b) n z (i+1) t)) +
      youngForce hα hu B n z y i t := by
  let q := strip hα hu.le B (T_pos b) n z (i+1) t
  have hU := trial_material_velocity hp hS hi ht hf y q
  dsimp only at hU
  rw [sub_add_cancel] at hU
  have ht' := Icc_subset_Icc_right hS ht
  have hδ := (y i).F.δ_pos (w_pos b i) ht'
  rw [← OldField.scaled_frame,hU]
  exact scaled_sum hα hu hδ (localCut_pos _ _ _) ((y i).F.unit t ht')
    (strip_regular hα hu.le B (T_pos b) n z (i+1) ht')
    (younger_regular hα hu.le B n z (i+1) ht')


def packetDrift (z : Trials Ω α b first c C) (y : ℕ → Stage b) (i : ℕ) (t : ℝ) (W : Field) :=
  localRate α y i t (Schauder.amplitude z (i+1)) • packetVelocity α b i W

theorem residual_error (hp : physical hα hu n B z S) (hS : S ≤ T b)
    (hi : i+1 ≤ n) (ht : t ∈ Icc 0 S) (hf : 0 < first) {W : Field}
    (hW : ContDiff ℝ (4:ℕ) W)
    (himp : Improved α b D m i (span y first t (i+1)) (axis y (i+1) t)
      (strip hα hu.le B (T_pos b) n z (i+1) t) W)
    {x : Point} (hx : ‖x‖ + 2 * localCut α b i ≤ 2 * localWidth α b i) :
    let a := localRate α y i t (Schauder.amplitude z (i+1))
    ‖(y i).F.residual (w b i) (Clock.physicalVelocity hα hu.le B (datum n z)) t x -
      packetDrift z y i t W x‖ ≤
      ‖TrialYoung.outer hα hu B n i (localCut α b i) z (y i) t x‖ +
        |a| * (2 * kernelMass α * Real.exp (-19 * Q b (i+1) ^ m)) +
        ‖youngForce hα hu B n z y i t x‖ := by
  intro a
  let p := strip hα hu.le B (T_pos b) n z (i+1) t
  let V := packetVelocity α b i (pulled y i t p) x
  let Z := packetVelocity α b i W x
  let Y := youngForce hα hu B n z y i t x
  let A := TrialYoung.outer hα hu B n i (localCut α b i) z (y i) t x
  have ht' := Icc_subset_Icc_right hS ht
  have he : ‖V-Z‖ ≤ 2 * kernelMass α * Real.exp (-19 * Q b (i+1) ^ m) :=
    local_comparison hα hu (strip_regular hα hu.le B (T_pos b) n z (i+1) ht') hW himp hx
  rw [residual_eq hp hS hi ht hf y]
  change ‖A + a • V + Y - a • Z‖ ≤ ‖A‖ + _ + ‖Y‖
  rw [show A + a • V + Y - a • Z = A + a • (V-Z) + Y by rw [smul_sub]; abel]
  refine (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
    (add_le_add_right ?_ _)) _)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

end Geometry
end GsqgSingular.RecoveryEnergy
