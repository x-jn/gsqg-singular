/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseInitial
public import GsqgSingular.GraphLevelComparison

@[expose] public section

/-!
# Spatial profile estimates directly in the Fourier path norm
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace GsqgSingular.GraphLevel.ErrorMode.Time
open Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)

variable {S ε : ℝ} {μ : Measure ℝ} {W : Weights (J S)}
    {φ : ℝ → ℝ} {m n : ℕ}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 950000

theorem scaled_profile (hφ : Band.Bump ε φ) (he : 0 < ε) (he' : ε ≤ 1/10)
    {B : ℝ} (hB : 0 ≤ B) (n : ℕ) (hm : n+1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : 0 ≤ S) (u : Strip W μ ε m)
      (t : J S) (lam : ℝ → ℝ), lam t = W.ω t → W.w t * ‖u‖ ≤ B →
      Admissible ε (J S) (signedDensity φ) (column h u 0) →
      let v := scalarPath (signedDensity φ) lam (column h u 0) t
      ContDiff ℝ (n+1 : ℕ) v ∧ ∀ k ≤ n+1, ∀ z, ‖iteratedFDeriv ℝ k v z‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := spatial_estimate hφ he he' n
    (show 0 ≤ (2:ℝ)^m*B by positivity)
  refine ⟨C,hC,?_⟩
  intro ht u t lam hl hu A
  refine h (J S) (column ht u 0) lam t A t.property ?_
  rw [hl]
  apply ((rescaled_bound ht he he' u t).truncate hm).enlarge
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

/-- Stability of the entire inverse-label profile under a change of
the Fourier trajectory, at the same time and scale. -/
theorem scaled_difference (hφ : Band.Bump ε φ) (he : 0 < ε) (he' : ε ≤ 1/10)
    {B : ℝ} (hB : 0 ≤ B) (n : ℕ) (hm : n+1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : 0 ≤ S) (u v : Strip W μ ε m)
      (t : J S) (lam : ℝ → ℝ), lam t = W.ω t → W.w t * ‖u‖ ≤ B → W.w t * ‖v‖ ≤ B →
      Admissible ε (J S) (signedDensity φ) (column h u 0) →
      Admissible ε (J S) (signedDensity φ) (column h v 0) →
      let f := scalarPath (signedDensity φ) lam (column h u 0) t -
        scalarPath (signedDensity φ) lam (column h v 0) t
      ContDiff ℝ n f ∧ ∀ k ≤ n, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ C * W.w t * ‖u-v‖ := by
  obtain ⟨C,hC,h⟩ := profile_difference hφ he he' n
    (show 0 ≤ (2:ℝ)^m*B by positivity)
  refine ⟨C*2^m,by positivity,?_⟩
  intro ht u v t lam hl hu hv A B' f
  have h₁ := ((rescaled_bound ht he he' u t).truncate hm).enlarge
    (show 2^m*W.w t*‖u‖ ≤ 2^m*B from by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu (by positivity))
  have h₂ := ((rescaled_bound ht he he' v t).truncate hm).enlarge
    (show 2^m*W.w t*‖v‖ ≤ 2^m*B from by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv (by positivity))
  have h₃ := (rescaled_sub ht he he' u v t).truncate ((Nat.le_succ n).trans hm)
  rw [← hl] at h₁ h₂ h₃
  have hw := W.w_pos t
  have h₄ := h _ _ _ _ lam lam _ _ A t.property B' t.property h₁ h₂ _
    (show 0 ≤ 2^m*W.w t*‖u-v‖ by positivity) h₃
  refine ⟨h₄.1,fun k hk z => ?_⟩
  exact (h₄.2 k hk z).trans_eq (by ring)

end GsqgSingular.GraphLevel.ErrorMode.Time
