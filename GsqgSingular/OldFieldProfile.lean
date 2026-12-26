/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldRows
public import GsqgSingular.OldFieldPlateau
public import GsqgSingular.RecoveryEnergyTests

@[expose] public section

/-!
# Pointwise profile data from the energy test

The physical square test is precisely the comparison on a closed ball
for the product norm. No area factor enters the change of notation.
-/

noncomputable section
open Set Real Filter
namespace GsqgSingular.OldField
open LayerScale Scales FrameChain
open TrialUpdate (Trials)
open Causal.Observed (comparison comparison_pos accuracy accuracy_pos)
open RecoveryEnergy (Bounds discrepancy)

variable {α b m B D first c C R S t : ℝ} {i n : ℕ}
  {W : ℕ → Schauder.Window} {z : Trials W α b first c C} {y : ℕ → Stage b}
  {P : ℕ → Path} {ha : 1 < α} {hu : α < 2}

theorem test_box (R : ℝ) : Metric.closedBall (0 : Point) R = GlobalEnergy.box R := by
  ext x
  rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,
    abs_le,abs_le]
  change _ ↔ ((-R ≤ x.1 ∧ -R ≤ x.2) ∧ (x.1 ≤ R ∧ x.2 ≤ R))
  tauto

theorem PlateauPrefix.mono (h : PlateauPrefix ha hu B n z y i R S) {j : ℕ} (hj : j ≤ i) :
    PlateauPrefix ha hu B n z y j R S :=
  fun t ht k hk => h t ht k (hk.trans hj)

theorem trial_profile (hf : 0 < first) (hS : S ≤ T b) (hi : i+1 ≤ n) (ht : t ∈ Icc 0 S)
    (hL : 4 ≤ comparison α b i)
    (hp : PlateauPrefix ha hu B n z y (i+1) R S) (hh : Bounds ha hu B S D m n z y P)
    (hP : Measurable (P i t)) (hP' : ∀ x, P i t x ∈ Icc 0 1)
    (h₀ : Plateau (comparison α b i) (P i t)) :
    Profile (width b first (lengths y) (i+1) t) (comparison α b i) (accuracy m b i)
      ((y i).F.e t) (FiniteHistory.strip ha hu.le B (T_pos b) n z (i+1) t) (P i t) := by
  have ht' := Icc_subset_Icc_right hS ht
  have hδ : 0 < width b first (lengths y) (i+1) t :=
    width_pos hf (fun k _ => (y k).F.positive _ ht')
  have hbound {x : ℝ} (hx : x ∈ Icc 0 1) : |x| ≤ 1 := (abs_of_nonneg hx.1).trans_le hx.2
  refine ⟨hδ,hL,accuracy_pos _ _ _,(y i).F.unit t ht',
    FiniteHistory.strip_regular ha hu.le B (T_pos b) n z (i+1) ht',
    fun x => hbound (TrialYoung.strip_range ha hu.le B n z (i+1) ⟨t,ht'⟩ x),
    hP,fun x => hbound (hP' x),hp t ht (i+1) le_rfl,h₀,?_⟩
  rw [test_box]
  exact (Real.sqrt_le_iff.mp (hh.2 i hi t ht)).2

theorem eventually_profile_length (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, ∀ i, 4 ≤ comparison α b i := by
  filter_upwards [Causal.Observed.interpolation_budget ha hu (m := 1) le_rfl 0] with b hb
  intro i
  have h := (hb i).1
  rw [rpow_zero] at h
  linarith only [h]

end GsqgSingular.OldField
end
