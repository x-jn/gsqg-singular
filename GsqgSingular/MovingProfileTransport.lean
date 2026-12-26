/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileGreen
public import GsqgSingular.MovingProfileBase

@[expose] public section

/-!
# Terminal transport on the support of the graph

The principal-value estimate uses the difference from the shear on
the horizontal footprint of the kernel. No smallness of the full
velocity is needed. The large horizontal drift only multiplies a
small horizontal derivative.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile
open OldField EarlyKernel
open GlobalEnergy (step axis)
open GraphLevel (signedDensity)

variable {α d e r B F A v : ℝ} {φ : ℝ → ℝ} {f : Field} {x : Point}

def nearShear (φ : ℝ → ℝ) (d A : ℝ) (f : Field) : Prop :=
  ∀ y : Point, |y.1| ≤ 2*d →
    |f y - strip φ y| ≤ A ∧ ‖fderiv ℝ (f-strip φ) y‖ ≤ A

theorem strip_linear (hp : Band.Bump e φ) (x h : Point) :
    fderiv ℝ (strip φ) x h = -signedDensity φ x.2 * h.2 := by
  have hh := strip_dy hp x
  have he : h = h.1 • ((1,0) : Point) + h.2 • ((0,1) : Point) := by
    ext <;> simp
  have hd := strip_dx hp x
  unfold FirstProfile.Dx at hd
  unfold FirstProfile.Dy at hh
  rw [show fderiv ℝ (strip φ) x h = fderiv ℝ (strip φ) x
    (h.1 • ((1,0) : Point) + h.2 • ((0,1) : Point)) from congrArg _ he,
    map_add,map_smul,map_smul,hd,smul_zero,zero_add,smul_eq_mul,← hh,neg_neg,mul_comm]

theorem strip_pointwise (ha : 1 < α) (hu : α < 2) (hd : 0 < d)
    (hp : Band.Bump e φ) (he : e ≤ 1/10)
    (hB : 1 ≤ B) (hb : ∀ y, |signedDensity φ y| ≤ B) (x : Point) :
    ‖Kd α d (strip φ) x‖ ≤ cost α * (2*B) := by
  refine Kd_pointwise ha hu hd ((strip_smooth hp).of_le (by simp)) (zero_le_one.trans hB)
    (fun y _ => ((strip_shear hp he).bound y).trans hB) ?_
  intro i y _
  rw [step,one_smul,strip_linear hp,abs_mul,abs_neg]
  cases i
  · simpa [axis] using zero_le_one.trans hB
  · simpa [axis] using hb y.2

theorem perturbation_pointwise (ha : 1 < α) (hu : α < 2) (hd : 0 < d)
    (hp : Band.Bump e φ) (hf : ContDiff ℝ 1 f) (hA : 0 ≤ A)
    (hs : nearShear φ d A f) (hx : |x.1| ≤ d) :
    ‖Kd α d (f-strip φ) x‖ ≤ cost α * (2*A) := by
  have h (y : Point) (hy : ‖x-y‖ ≤ d) := hs y (by
    have h₀ : |x.1-y.1| ≤ d := (norm_fst_le (x-y)).trans hy
    have h₁ := abs_le.mp hx
    have h₂ := abs_le.mp h₀
    exact abs_le.mpr ⟨by linarith,by linarith⟩)
  refine Kd_pointwise ha hu hd (hf.sub ((strip_smooth hp).of_le (by simp)))
    hA (fun y hy => (h y hy).1) ?_
  intro i y hy
  rw [step,one_smul]
  have hn : ‖axis i‖ = 1 := by cases i <;> simp [axis,Prod.norm_def]
  exact ((fderiv ℝ (f-strip φ) y).le_opNorm _).trans (by
    rw [hn,mul_one]
    exact (h y hy).2)

theorem transport_velocity (ha : 1 < α) (hu : α < 2) (hd : 0 < d)
    (hp : Band.Bump e φ) (he : e ≤ 1/10)
    (hB : 1 ≤ B) (hb : ∀ y, |signedDensity φ y| ≤ B)
    (hf : ContDiff ℝ 1 f) (hr : r ∈ Icc 0 1)
    (hs : nearShear φ d (B*r) f) (hx : |x.1| ≤ d) :
    ‖Kd α d f x‖ ≤ 4*cost α*B ∧
    |(Kd α d f x).2| ≤ 2*cost α*B*r := by
  have hc := cost_pos ha
  have hB' := zero_lt_one.trans_le hB
  have h₁ := strip_pointwise ha hu hd hp he hB hb x
  have h₂ := perturbation_pointwise ha hu hd hp hf (mul_nonneg hB'.le hr.1) hs hx
  have hg : ContDiff ℝ 1 (strip φ) := (strip_smooth hp).of_le (by simp)
  have heq := Kd_add ha hu hd (hf.sub hg) hg
  change Kd α d (f - strip φ + strip φ) = Kd α d (f - strip φ) + Kd α d (strip φ) at heq
  rw [sub_add_cancel] at heq
  rw [heq,Pi.add_apply,Prod.snd_add,strip_vertical ha hu hd hp,add_zero]
  constructor
  · refine (norm_add_le _ _).trans ((add_le_add h₂ h₁).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left hr.2 (by positivity : 0 ≤ cost α*B)]
  · exact (norm_snd_le (Kd α d (f-strip φ) x)).trans (h₂.trans_eq (by ring))

end GsqgSingular.MovingProfile
end
