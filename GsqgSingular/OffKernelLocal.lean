/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffKernelLayers

@[expose] public section

/-! # Local observations of both fields from a single prefix -/

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace GsqgSingular.OffCenter

open SmoothLimit Synthesis SmoothStability

variable {α r : ℝ} {x : Point} {f g : Field}

theorem word_agreement (h : f =ᶠ[𝓝 x] g) (w : List Bool) :
    differential w f x = differential w g x := by
  induction w generalizing f g with
  | nil => exact h.eq_of_nhds
  | cons d w ih =>
    have hd : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := h.fderiv
    rw [differential,differential]
    refine ih ?_
    filter_upwards [hd] with y hy
    rw [hy]

theorem split_scalar {θ h : Field} (hr : 0 < r) (hs : θ = g+h)
    (hz : ∀ z ∈ closedBall x r, h z = 0) (w : List Bool) :
    differential w θ x = differential w g x := by
  apply word_agreement
  filter_upwards [closedBall_mem_nhds x hr] with y hy
  rw [hs,Pi.add_apply,hz _ hy,add_zero]

theorem lift_velocity_word {A B : ℝ} (hu : α ≤ 2) (hg : SmoothPeriodic g) (w : List Bool)
    (h₁ : ∀ z ∈ cell, |differential w (fun y => (velocity α g y).1) z| ≤ A)
    (h₂ : ∀ z ∈ cell, |differential w (fun y => (velocity α g y).2) z| ≤ B)
    (x : Point) :
    |differential w (fun y => (velocity α g y).1) x| ≤ A ∧
    |differential w (fun y => (velocity α g y).2) x| ≤ B := by
  have hc := velocity_smooth hu hg
  have hp := velocity_periodic α g
  have hs₁ : SmoothPeriodic (fun y => (velocity α g y).1) :=
    ⟨hc.fst,fun y k => congrArg Prod.fst (hp y k)⟩
  have hs₂ : SmoothPeriodic (fun y => (velocity α g y).2) :=
    ⟨hc.snd,fun y k => congrArg Prod.snd (hp y k)⟩
  exact ⟨lift_word hs₁ w h₁ x,lift_word hs₂ w h₂ x⟩

/-- Interior estimates for the same scalar and Fourier velocity throughout
the smaller ball. Only the prefix needs global derivative bounds. -/
theorem split_local (ha : 1 < α) (hu : α < 2) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧
      ∀ (m : ℕ) {θ g h : Field} {u : Point → Point} {M A B D : ℝ} {x : Point},
      SmoothPeriodic θ → SmoothPeriodic g → θ = g + h →
      Continuous u → Periodic u → VelocityLaw α θ u →
      (∀ z, |h z| ≤ M) → (∀ y ∈ closedBall x (2*r), h y = 0) →
      ∀ w : List Bool, w.length ≤ m →
      (∀ z ∈ cell, |differential w g z| ≤ A) →
      (∀ z ∈ cell, |differential w (fun y => (velocity α g y).1) z| ≤ B) →
      (∀ z ∈ cell, |differential w (fun y => (velocity α g y).2) z| ≤ D) →
      ∀ z ∈ closedBall x r, |differential w θ z| ≤ A ∧
        |differential w (fun y => (u y).1) z| ≤ max B D + C m * M ∧
        |differential w (fun y => (u y).2) z| ≤ max B D + C m * M := by
  obtain ⟨C,hC,hv⟩ := split_velocity ha hu r hr
  refine ⟨C,hC,?_⟩
  intro m θ g h u M A B D x hθ hg he hc hp hl hb hz w hw h₀ h₁ h₂ z hzx
  have he' (y : Point) (hy : y ∈ closedBall z r) : h y = 0 := by
    apply hz
    rw [mem_closedBall,two_mul]
    exact (dist_triangle _ z _).trans (add_le_add (mem_closedBall.mp hy) (mem_closedBall.mp hzx))
  obtain ⟨hg₁,hg₂⟩ := lift_velocity_word hu.le hg w h₁ h₂ z
  refine ⟨?_,hv m hθ hg he hc hp hl hb he' w hw
    (hg₁.trans (le_max_left _ _)) (hg₂.trans (le_max_right _ _))⟩
  rw [split_scalar hr he he' w]
  exact lift_word hg w h₀ z

end GsqgSingular.OffCenter
