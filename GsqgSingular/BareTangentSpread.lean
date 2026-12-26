/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentChord

@[expose] public section

/-!
# The variation of the label on the near kernel

Proximity at the final time suffices. The earlier separation is at
most twice the enlarged width times the growth constant. This cancels
the inverse width in the bound on the second derivative.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace GsqgSingular.BareTangent
open TorusFlow
open OldFlow (CommonGrowth normE)
open MovingFrame (Mat)

variable {T w δ R h κ η : ℝ} {U : Velocity} {D : ℝ → Set Mat}
variable {S : Set Point} {g : ℝ → ℝ}

theorem segment_spread {F : Point → Point} {x y : Point} (hc : ContDiff ℝ ∞ F)
    (hδ : 0 < δ) (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hh : 0 ≤ h)
    (h₂ : ∀ z ∈ segment ℝ x y, δ * ‖iteratedFDeriv ℝ 2 F z‖ ≤ κ)
    (hxy : PV.radius (x-y) ≤ R*(2*h*δ)) (v : Point) :
    normE ((fderiv ℝ F x - fderiv ℝ F y) v) ≤ 4*h*R*κ * normE v := by
  have hh' (z) (hz : z ∈ segment ℝ x y) : ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ κ/δ := by
    have he : ‖fderiv ℝ (fderiv ℝ F) z‖ = ‖iteratedFDeriv ℝ 2 F z‖ :=
      ((norm_iteratedFDeriv_fderiv (n := 1)).symm.trans (norm_iteratedFDeriv_one _)).symm
    rw [he, le_div_iff₀ hδ, mul_comm]
    exact h₂ _ hz
  have hs := (convex_segment (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hc.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z)
    hh' (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
  have he := hs.trans (mul_le_mul_of_nonneg_left
    ((PV.norm_le_radius _).trans hxy) (div_nonneg hκ hδ.le))
  refine (OldFlow.normE_le_norm _).trans ?_
  refine (mul_le_mul_of_nonneg_left (((fderiv ℝ F x - fderiv ℝ F y).le_opNorm v).trans
    (mul_le_mul he (OldFlow.norm_le_normE v) (norm_nonneg _) (by positivity)))
    zero_le_two).trans_eq ?_
  field_simp
  ring

theorem Chords.gap {u : Regular T U} (hc : Chords u S D g w h κ)
    (hu : Family (fun s : Icc 0 T => U s)) (hGr : CommonGrowth D g 0 T R)
    (hg : ∀ r ∈ Icc 0 T, 0 < g r) (hR : 0 ≤ R) (hw : 0 < w) (hh : 0 ≤ h) (hκ : 0 ≤ κ)
    (q : Icc 0 T) (x : Point) (hx : x ∈ transported u S q)
    (y : Point) (hy : y ∈ transported u S q)
    (hr : PV.radius (x-y) ≤ 2*((w/g q)*h)) (s : ℝ) (hs : s ∈ Icc 0 q.val) (v : Point) :
    normE ((pathMatrix u q x s - pathMatrix u q y s) v) ≤ 4*h*R*κ * normE v := by
  let p : Icc 0 T := ⟨s,hs.1,hs.2.trans q.property.2⟩
  have hc' := hc q x hx y hy hr
  have hxy : PV.radius (tracePath u q x q - tracePath u q y q) ≤ (2*h*w)/g q := by
    rw [trace_start, trace_start]
    exact hr.trans_eq (by ring)
  have he := backward_chord u hu hGr hg hR (by positivity : 0 ≤ 2*h*w)
    (trace_solves u q x) (trace_solves u q y)
    (fun t z hz => ⟨(hc' t z hz).1,(hc' t z hz).2.1⟩) q p hs.2 hxy
  rw [mul_div_assoc] at he
  exact segment_spread (hu.slice p) (div_pos hw (hg _ p.property)) hκ hR hh
    (fun z hz => (hc' p z hz).2.2) he v

theorem Chords.parallel {u : Regular T U} (hc : Chords u S D g w h κ)
    (hu : Family (fun s : Icc 0 T => U s)) (hGr : CommonGrowth D g 0 T R)
    (hg : ∀ r ∈ Icc 0 T, 0 < g r) (hg₀ : g 0 = 1) (hR : 0 ≤ R)
    (hw : 0 < w) (hh : 0 < h) (hκ : 0 ≤ κ) (hη : 0 ≤ η)
    (hsmall : T*(R^2*(4*h*R*κ))*(h*R) ≤ η) (q : Icc 0 T) :
    Parallel (transported u S q) (directions u D g w R h q) ((w/g q)*h) η :=
  directions_parallel u hu hGr hg hg₀ hw hR (hc.sample hg hw.le hh.le)
    q hh (by positivity : 0 ≤ 4*h*R*κ) hη hsmall
    (hc.gap hu hGr hg hR hw hh.le hκ q)

end GsqgSingular.BareTangent
