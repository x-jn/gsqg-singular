/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungMoment

@[expose] public section

/-!
# Lowering the jet order of the whole packet

The localization commutes with truncating a jet, before the resulting
graph is evaluated. The only summability input is at the higher order.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set Real
open scoped ENNReal

namespace GsqgSingular.PreparedYoung.Packet
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Admissible CutBound)
open PacketBudget (gridWeight multiplier)

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] {W : Weights T}
    {G : Grid} {E : Set ℝ} [CompactSpace E] {m p : ℕ} {K ρ Δ B c : ℝ}

theorem cost_lower {A : ℤ → ℂ} (ha : Summable (PacketBudget.windowCost G (m+1) K ρ A)) :
    Summable (PacketBudget.windowCost G m K ρ A) := by
  refine Summable.of_nonneg_of_le (PacketBudget.windowCost_nonneg _ _ _ _ _) (fun j => ?_) ha
  unfold PacketBudget.windowCost gridWeight multiplier
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (Nat.le_succ _))
    (exp_pos _).le) (norm_nonneg _)

theorem project_mask (a : Admissible W K ρ) {A : ℤ → ℂ}
    (ha : Summable (PacketBudget.windowCost G (m+1) K ρ A)) (u : Paths G K W E (m+1)) :
    project (a.mask G E (m+1) A u) = a.mask G E m A (project u) := by
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  rw [project_coeff]
  have hv : HasSum (fun n => A n • Horizontal.Capped.coeff u (j-n) t) (Horizontal.Capped.coeff (a.mask G E (m+1) A u) j t) :=
    hasSum_apply (a.mask_coeff ha u j) t
  have hw : HasSum (fun n => A n • Horizontal.Capped.coeff (project u) (j-n) t)
      (Horizontal.Capped.coeff (a.mask G E m A (project u)) j t) :=
    hasSum_apply (a.mask_coeff (cost_lower ha) (project u) j) t
  refine ((derivativeCLM E (m+1) (show 0+m ≤ m+1 by omega)).hasSum hv).unique
    (hw.congr_fun fun n => ?_)
  rw [project_coeff,map_smul]

variable (a : Admissible W K ρ) (hb : CutBound G Δ 0 (m+1) K ρ B c)

include hb
theorem project_win (u : Paths G K W E (m+1)) :
    project (win a Δ u) = win a Δ (project u) :=
  project_mask a hb.summable u

theorem project_dx (u : Paths G K W E (m+1)) :
    project (dx a Δ u) = dx a Δ (project u) :=
  project_mask a hb.dx.1 u

theorem project_layer (j : ℕ) (u : Paths G K W E (m+1)) :
    project (layer a Δ j u) = layer a Δ j (project u) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [layer_succ,project_win a hb,ih,layer_succ]

omit hb in
theorem project_add (u v : Paths G K W E (m+1)) :
    project (u+v) = project u + project v := by
  unfold project
  rw [map_add]

omit hb in
theorem project_smul (s : ℂ) (u : Paths G K W E (m+1)) :
    project (s • u) = s • project u := by
  unfold project
  rw [map_smul]

omit hb in
theorem project_sum (S : Finset ℕ) (u : ℕ → Paths G K W E (m+1)) :
    project (∑ j ∈ S, u j) = ∑ j ∈ S, project (u j) := by
  unfold project
  rw [map_sum]

theorem project_remainder (p : ℕ) (v : Paths G K W E (m+1))
    (Z P : ℕ → Paths G K W E (m+1)) :
    project (remainder a Δ p v Z P) =
      remainder a Δ p (project v) (fun j => project (Z j)) (fun j => project (P j)) := by
  simp only [remainder,series,derivativePart,project_add,project_sum,project_smul,
    project_dx a hb,project_layer a hb]

theorem project_initial (p : ℕ) (u v : Paths G K W E (m+1))
    (Z P : ℕ → Paths G K W E (m+1)) :
    project (initial a Δ p u v Z P) =
      initial a Δ p (project u) (project v)
        (fun j => project (Z j)) (fun j => project (P j)) := by
  rw [decompose,decompose,project_add,project_win a hb,project_remainder a hb]

theorem project_primitive (p : ℕ) (v : Paths G K W E (m+1))
    (P : ℕ → Paths G K W E (m+1)) :
    project (primitive a Δ p v P) =
      primitive a Δ p (project v) (fun j => project (P j)) := by
  simp only [primitive,series,project_add,project_sum,project_win a hb,project_layer a hb]

end GsqgSingular.PreparedYoung.Packet
