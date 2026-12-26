/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffKernel
public import GsqgSingular.StripLimitC1
public import GsqgSingular.GlobalEnergyMargin

@[expose] public section

/-!
# A velocity estimate for a finite prefix and a separated tail

The prefix bound is local in space. No derivative of the tail occurs
on the right. The conclusion applies to the velocity specified by the
Fourier law without a particular choice of Fourier synthesis.
-/

noncomputable section
open Metric Set
open scoped ContDiff
namespace GsqgSingular.OffCenter

open SmoothLimit SmoothStability Synthesis

variable {α A : ℝ} {f : Field}

theorem lift_word (hf : SmoothPeriodic f) (w : List Bool)
    (h : ∀ z ∈ cell, |differential w f z| ≤ A) (x : Point) :
    |differential w f x| ≤ A := by
  obtain ⟨y,hy,k,rfl⟩ := Quotient.exists_cell x
  rw [(StripLimit.differential_smooth w hf).2 y k]
  exact h y hy

theorem word_of_sum {g : Field} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (w : List Bool) :
    differential w (f+g) = differential w f + differential w g := by
  induction w generalizing f g with
  | nil => rfl
  | cons d w ih =>
    let D : Field → Field := fun p x => fderiv ℝ p x (Spatial.dir d)
    have he : D (f+g) = D f + D g := by
      funext x
      exact congrArg (fun L : Point →L[ℝ] ℝ => L (Spatial.dir d))
        (fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x))
    change differential w (D (f+g)) = differential w (D f) + differential w (D g)
    rw [he]
    exact ih (f := D f) (g := D g)
      ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
      ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

private theorem word_sum_bound {g : Field} {w : List Bool} {x : Point} {B : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (ha : |differential w f x| ≤ A) (hb : |differential w g x| ≤ B) :
    |differential w (f+g) x| ≤ A + B := by
  rw [word_of_sum hf hg,Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

/-- The order is fixed before the scalar, the evaluation point and the
actual velocity. Both components use the same constant. -/
theorem split_velocity (ha : 1 < α) (hu : α < 2) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧
      ∀ (m : ℕ) {θ g h : Field} {u : Point → Point} {M A : ℝ} {x : Point},
      SmoothPeriodic θ → SmoothPeriodic g → θ = g + h →
      Continuous u → Periodic u → VelocityLaw α θ u →
      (∀ z, |h z| ≤ M) → (∀ y ∈ closedBall x r, h y = 0) →
      ∀ w : List Bool, w.length ≤ m →
      |differential w (fun y => (velocity α g y).1) x| ≤ A →
      |differential w (fun y => (velocity α g y).2) x| ≤ A →
      |differential w (fun y => (u y).1) x| ≤ A + C m * M ∧
      |differential w (fun y => (u y).2) x| ≤ A + C m * M := by
  obtain ⟨K,hK,hfar⟩ := far_velocity_pos ha hu r hr
  let C (m : ℕ) := ∑ i ∈ Finset.range (m+1), K i
  have hC {n m : ℕ} (hnm : n ≤ m) : K n ≤ C m :=
    Finset.single_le_sum (f := K) (fun i _ => (hK i).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hnm))
  refine ⟨C,fun m => (hK m).trans_le (hC le_rfl),?_⟩
  intro m θ g h u M A x hθ hg he hc hp hl hb heq w hw h₁ h₂
  have hh : SmoothPeriodic h := by
    have h' := GlobalEnergy.sub_reg hθ hg
    rwa [he,add_sub_cancel_left] at h'
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  obtain ⟨h₃,h₄⟩ := hfar h hh M hM hb x heq w
  have hs := mul_le_mul_of_nonneg_right (hC hw) hM
  have hvg := velocity_smooth hu.le hg
  have hvh := velocity_smooth hu.le hh
  have hv := FourierUnique.velocity_unique hc (velocity_smooth hu.le hθ).continuous
    hp (velocity_periodic _ _) hl (velocity_law hu.le hθ)
  rw [hv,he,GlobalEnergy.velocity_sum_two hu.le hg hh]
  exact ⟨word_sum_bound hvg.fst hvh.fst h₁ (h₃.trans hs),
    word_sum_bound hvg.snd hvh.snd h₂ (h₄.trans hs)⟩

end GsqgSingular.OffCenter
