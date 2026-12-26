/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialUpdate

@[expose] public section

/-!
# A compact trial space before the support equations

The uncorrected trials only need parity, the range, a fixed maximum and
derivative caps. A strip's precise support is an output of its assignment.
In particular the product space contains the constant profiles even when
no waves have yet been chosen.
-/

noncomputable section
open Set Real
namespace GsqgSingular.TrialUpdate
open SmoothStability SmoothLimit FiniteHistory Scales
open Schauder (Window)

variable {α b first c C : ℝ} {K : ℕ → ℝ} {i : ℕ}

theorem ref_bounds (hf : 0 < first) (hf' : first ≤ 1) (b : ℝ) (i : ℕ) :
    referenceWidth b first i ∈ Ioc (0:ℝ) 1 := by
  cases i with
  | zero => exact ⟨hf,hf'⟩
  | succ j => exact ⟨w_pos b j,(w_lt_one b j).le⟩

/-- The same cap applies to all profiles regardless of row length. -/
def box (b first : ℝ) (K : ℕ → ℝ) (i : ℕ) : Window where
  plateau := {0}
  exterior := ∅
  cap := fun v => K v.length / referenceWidth b first i ^ v.length

theorem box_mem (hf : 0 < first) (hf' : first ≤ 1) (p : Smooth) :
    p ∈ (box b first K i).profiles ↔
      (∀ x, p.val x ∈ Icc (0:ℝ) 1) ∧ (∀ x, p.val (-x) = p.val x) ∧ p.val 0 = 1 ∧
      ∀ v : List Bool, referenceWidth b first i ^ v.length * ‖jet v p‖ ≤ K v.length := by
  have hδ := (ref_bounds hf hf' b i).1
  simp only [Schauder.Window.profiles, box, mem_ofPred_eq, mem_singleton_iff, forall_eq,
    notMem_empty, false_implies, implies_true, true_and, le_div_iff₀' (pow_pos hδ _)]

def unity : Smooth := ⟨fun _ => 1,contDiff_const,fun _ _ => rfl⟩

private theorem jet_constant (v : List Bool) {a : ℝ} (ha : |a| ≤ 1) (x : Point) :
    |differential v (fun _ => a) x| ≤ 1 := by
  induction v generalizing a with
  | nil => exact ha
  | cons d v ih =>
    simp only [differential, fderiv_const_apply]
    exact ih (a := 0) (by simp)


theorem box_nonempty (hf : 0 < first) (hf' : first ≤ 1) (hK : ∀ m, 1 ≤ K m) (b : ℝ) (i : ℕ) :
    (box b first K i).profiles.Nonempty := by
  refine ⟨unity,(box_mem hf hf' _).mpr ⟨fun _ => ⟨zero_le_one,le_rfl⟩,
    fun _ => rfl,rfl,?_⟩⟩
  intro v
  obtain ⟨hd,h₁⟩ := ref_bounds hf hf' b i
  have h : ‖jet v unity‖ ≤ 1 := by
    refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x => ?_
    rw [jet_eq, Real.norm_eq_abs]
    exact jet_constant v (a := 1) (by simp) x
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hd.le h₁)).trans (h.trans (hK _))

theorem box_caps (hf : 0 < first) (hf' : first ≤ 1) (hK : ∀ m, 1 ≤ K m) :
    caps b first (box b first K) := by
  intro m
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.range (m+1)) K
    ⟨m,Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  have h := zero_lt_one.trans_le (hK j)
  refine ⟨K j,h,?_⟩
  intro i v hv
  obtain ⟨hd,h₁⟩ := ref_bounds hf hf' b i
  change referenceWidth b first i ^ m *
      (K v.length / referenceWidth b first i ^ v.length) ≤ _
  calc
    _ ≤ referenceWidth b first i ^ v.length *
        (K v.length / referenceWidth b first i ^ v.length) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hd.le h₁ hv)
        (div_nonneg (zero_le_one.trans (hK _)) (pow_pos hd _).le)
    _ = K v.length := mul_div_cancel₀ _ (pow_pos hd _).ne'
    _ ≤ K j := hj _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hv))
    _ ≤ _ := le_mul_of_one_le_right h.le (Real.one_le_rpow (one_le_Q b i) h.le)

end GsqgSingular.TrialUpdate
