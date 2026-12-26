/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileTransport

@[expose] public section

/-!
# A quantitative estimate of the terminal time derivative

All velocities below use the full principal value. Assumptions on the
exterior velocity are needed only where the spatial gradient is nonzero.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open OldField EarlyKernel
open GraphLevel (signedDensity)

variable {α d e r B F A v u : ℝ} {φ : ℝ → ℝ} {f : Field} {x : Point}

def transportCost (α B F : ℝ) : ℝ :=
  1 + B*(F+4*cost α*B) + B*(F+2*cost α*B)

theorem transportCost_pos (ha : 1 < α) (hB : 0 ≤ B) (hF : 0 ≤ F) :
    0 < transportCost α B F := by
  have hc := cost_pos ha
  unfold transportCost
  positivity

theorem full_velocity {V U : Point} (ha : 1 < α) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hv : 0 ≤ v) (hr : 0 ≤ r) (hA : 1 ≤ A)
    (hV : ‖V‖ ≤ 4*cost α*B ∧ |V.2| ≤ 2*cost α*B*r)
    (hU : ‖U‖ ≤ F*A*v ∧ |U.2| ≤ F*r*v) :
    ‖U + v • V‖ ≤ (F+4*cost α*B)*A*v ∧
    |(U + v • V).2| ≤ (F+2*cost α*B)*r*A*v := by
  have hc := cost_pos ha
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hv]
    refine (add_le_add hU.1 (mul_le_mul_of_nonneg_left hV.1 hv)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 4*cost α*B*v)]
  · rw [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hv]
    refine (add_le_add hU.2 (mul_le_mul_of_nonneg_left hV.2 hv)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hA
      (by positivity : 0 ≤ (F+2*cost α*B)*r*v)]

theorem profile_pairing (hp : Band.Bump e φ) (hb : ∀ y, |signedDensity φ y| ≤ B)
    (hf : ContDiff ℝ 1 f) (hs : nearShear φ d (B*r) f)
    (hx : |x.1| ≤ d) (w : Point) :
    |fderiv ℝ f x w| ≤ (B*r)*‖w‖ + B*|w.2| := by
  have hh := hs x (hx.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hx) one_le_two))
  have h₁ : |fderiv ℝ (f-strip φ) x w| ≤ B*r*‖w‖ :=
    ((fderiv ℝ (f-strip φ) x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hh.2 (norm_nonneg _))
  have h₂ : |fderiv ℝ (strip φ) x w| ≤ B*|w.2| := by
    rw [strip_linear hp,abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)
  have he : fderiv ℝ f x w =
      fderiv ℝ (f-strip φ) x w + fderiv ℝ (strip φ) x w := by
    rw [fderiv_sub (hf.differentiable (by simp) x)
      ((strip_smooth hp).differentiable (by simp) x)]
    exact (sub_add_cancel (fderiv ℝ f x w) (fderiv ℝ (strip φ) x w)).symm
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem material_bound (ha : 1 < α) (hu : α < 2) (hd : 0 < d)
    (hp : Band.Bump e φ) (he : e ≤ 1/10)
    (hB : 1 ≤ B) (hb : ∀ y, |signedDensity φ y| ≤ B)
    (hf : ContDiff ℝ 1 f) (hr : r ∈ Icc 0 1)
    (hs : nearShear φ d (B*r) f) (hx : |x.1| ≤ d)
    (hF : 0 ≤ F) (hv : 0 ≤ v) {U : Point}
    (hU : fderiv ℝ f x ≠ 0 → ‖U‖ ≤ F*(1+|x.1|)*v ∧ |U.2| ≤ F*r*v)
    (hu' : |u + fderiv ℝ f x (U + v • Kd α d f x)| ≤ r*v) :
    |u| ≤ transportCost α B F*r*(1+|x.1|)*v := by
  have hB' := zero_lt_one.trans_le hB
  have hh := le_add_of_nonneg_right (a := (1:ℝ)) (abs_nonneg x.1)
  have hh' := zero_le_one.trans hh
  have h₁ : r*v ≤ r*(1+|x.1|)*v :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hr.1 hh) hv
  by_cases h : fderiv ℝ f x = 0
  · have hc := cost_pos ha
    have hC : 1 ≤ transportCost α B F := by
      unfold transportCost
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    simp [h] at hu'
    exact (hu'.trans h₁).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr.1 hC) hh') hv)
  have hV := transport_velocity ha hu hd hp he hB hb hf hr hs hx
  have hw := full_velocity ha hB'.le hF hv hr.1 hh hV (hU h)
  have h₂ := (profile_pairing hp hb hf hs hx (U + v • Kd α d f x)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hw.1 (mul_nonneg hB'.le hr.1))
      (mul_le_mul_of_nonneg_left hw.2 hB'.le))
  have h₃ : |u| ≤ r*(1+|x.1|)*v + |fderiv ℝ f x (U + v • Kd α d f x)| := by
    have h₄ := (abs_sub _ _).trans (add_le_add (hu'.trans h₁)
      (le_refl |fderiv ℝ f x (U + v • Kd α d f x)|))
    rwa [add_sub_cancel_right] at h₄
  exact h₃.trans ((add_le_add le_rfl h₂).trans_eq (by unfold transportCost; ring))

end GsqgSingular.MovingProfile
end
