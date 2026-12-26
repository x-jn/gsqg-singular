/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PVCommutator
public import GsqgSingular.SmoothLimit

@[expose] public section

/-!
# Derivatives on a ball disjoint from the scalar support

The plateau estimate controls the actual Fourier velocity. The scalar
enters only through its supremum. All radii and orders can be chosen
after the constant in the Gevrey estimate.
-/

noncomputable section
open Set Metric
open scoped ContDiff
namespace GsqgSingular.OffCenter

open SmoothLimit SmoothStability Synthesis
open PV.Convolution (component)

variable {α r C : ℝ} {f : Field}

/-- Coordinate words have operator price one in the product norm. -/
theorem word_le_frechet (hf : ContDiff ℝ ∞ f) (w : List Bool) (x : Point) :
    |differential w f x| ≤ ‖iteratedFDeriv ℝ w.length f x‖ := by
  induction w generalizing f with
  | nil => simp only [differential,List.length_nil,norm_iteratedFDeriv_zero,Real.norm_eq_abs,le_refl]
  | cons i w ih =>
    rw [differential,List.length_cons]
    have hd := hf.fderiv_right (m := ∞) (by simp)
    refine (ih (f := fun z => fderiv ℝ f z (Spatial.dir i)) (hd.clm_apply contDiff_const)).trans ?_
    have h := norm_iteratedFDeriv_clm_apply_const (n := w.length) (x := x)
      (c := Spatial.dir i) hd.contDiffAt (by simp)
    rw [norm_iteratedFDeriv_fderiv,show ‖Spatial.dir i‖ = 1 by cases i <;>
      simp [Spatial.dir,Prod.norm_def],one_mul] at h
    exact h

/-- A factored form of the order-dependent constant.
Its radius dependence is r to the power 1 − α − n. -/
def farCost (α C r : ℝ) (n : ℕ) : ℝ :=
  C^(n+1) * (n.factorial : ℝ)^2 / r^α / r^((n:ℝ)-1)

theorem farCost_pos (hC : 0 < C) (hr : 0 < r) (α : ℝ) (n : ℕ) :
    0 < farCost α C r n := by
  have h : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  unfold farCost
  positivity

theorem farCost_eq (hr : 0 < r) (α C : ℝ) (n : ℕ) :
    farCost α C r n = C^(n+1) * (n.factorial : ℝ)^2 * r^(1 - α - (n:ℝ)) := by
  rw [farCost,div_div,← Real.rpow_add hr,div_eq_mul_inv,← Real.rpow_neg hr.le,
    show -(α + ((n:ℝ)-1)) = 1 - α - (n:ℝ) by ring]

/-- A nonzero constant plateau is also allowed. -/
theorem plateau_derivatives (ha : 1 < α) (hu : α < 2) :
    ∃ C > 0, ∀ r : ℝ, 0 < r → ∀ f : Field, SmoothPeriodic f →
      ∀ M : ℝ, (∀ z, |f z| ≤ M) → ∀ x : Point,
      (∀ y ∈ closedBall x r, f y = f x) → ∀ (n : ℕ) (i : Bool),
      ‖iteratedFDeriv ℝ n (fun y => component i (velocity α f y)) x‖ ≤
        farCost α C r n * M := by
  obtain ⟨C,hC,h⟩ := PV.Convolution.plateau_gevrey ha hu
  refine ⟨C,hC,?_⟩
  intro r hr f hf M hb x he n i
  have hp : 0 < r^α := Real.rpow_pos_of_pos hr _
  have hsize (z : Point) : |f z| ≤ (M/r^α)*r^α := by
    rw [div_mul_cancel₀ _ hp.ne']
    exact hb z
  have hlocal (y : Point) (hy : PV.radius (y-x) ≤ r/4) : f y = f x := by
    refine he y (mem_closedBall.mpr ?_)
    rw [dist_eq_norm]
    exact (PV.norm_le_radius _).trans (hy.trans (by linarith))
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hr ((n:ℝ)-1))).mp
  exact (h n r hr f hf (M/r^α) hsize x hlocal i).trans_eq (by
    unfold farCost
    have hr' : 0 < r^((n:ℝ)-1) := Real.rpow_pos_of_pos hr _
    rw [← mul_assoc (r^((n:ℝ)-1)),mul_div_cancel₀ _ hr'.ne',
      ← mul_div_assoc,div_mul_eq_mul_div])

/-- Simultaneous coordinate estimates, including order zero. -/
theorem far_velocity_gevrey (ha : 1 < α) (hu : α < 2) :
    ∃ C > 0, ∀ r : ℝ, 0 < r → ∀ f : Field, SmoothPeriodic f →
      ∀ M : ℝ, (∀ z, |f z| ≤ M) → ∀ x : Point,
      (∀ y ∈ closedBall x r, f y = 0) → ∀ w : List Bool,
      |differential w (fun y => (velocity α f y).1) x| ≤ farCost α C r w.length * M ∧
      |differential w (fun y => (velocity α f y).2) x| ≤ farCost α C r w.length * M := by
  obtain ⟨C,hC,h⟩ := plateau_derivatives ha hu
  refine ⟨C,hC,?_⟩
  intro r hr f hf M hb x he w
  have hv := velocity_smooth hu.le hf
  have hh := h r hr f hf M hb x
    (fun y hy => (he y hy).trans (he x (mem_closedBall_self hr.le)).symm) w.length
  exact ⟨(word_le_frechet hv.fst w x).trans (hh false),
    (word_le_frechet hv.snd w x).trans (hh true)⟩

theorem far_velocity_pos (ha : 1 < α) (hu : α < 2) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ f : Field, SmoothPeriodic f →
      ∀ M : ℝ, 0 ≤ M → (∀ z, |f z| ≤ M) → ∀ x : Point,
      (∀ y ∈ closedBall x r, f y = 0) → ∀ w : List Bool,
      |differential w (fun y => (velocity α f y).1) x| ≤ C w.length * M ∧
      |differential w (fun y => (velocity α f y).2) x| ≤ C w.length * M := by
  obtain ⟨C,hC,h⟩ := far_velocity_gevrey ha hu
  exact ⟨farCost α C r,farCost_pos hC hr α,fun f hf M _ => h r hr f hf M⟩

theorem far_velocity (ha : 1 < α) (hu : α < 2) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℕ → ℝ, ∀ f : Field, SmoothPeriodic f →
      ∀ M : ℝ, 0 ≤ M → (∀ z, |f z| ≤ M) → ∀ x : Point,
      (∀ y ∈ closedBall x r, f y = 0) → ∀ w : List Bool,
      |differential w (fun y => (velocity α f y).1) x| ≤ C w.length * M ∧
      |differential w (fun y => (velocity α f y).2) x| ≤ C w.length * M := by
  obtain ⟨C,_,h⟩ := far_velocity_pos ha hu r hr
  exact ⟨C,h⟩

end GsqgSingular.OffCenter
