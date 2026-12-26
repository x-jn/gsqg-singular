/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileGradient
public import GsqgSingular.MovingProfileMargins
public import GsqgSingular.OldFieldEigenJet
public import GsqgSingular.GraphKernelEigen

@[expose] public section

/-!
# Central first harmonic in the physical derivative norm

Only one vertical jet bound on the normalized eigenfunction is used.
The local constant paid in the matrix and derivative estimates is
fixed before the global packet estimates or the exterior fields.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open StripTimes PacketBudget
open Horizontal Horizontal.VerticalJet
open GraphLevel (bands shape Event)
open GraphKernel (firstWave phase norm_phase firstWave_bound)

variable {e α κ f μ L M K E D r l η x y X t : ℝ} {φ lam : ℝ → ℝ}
  {u : ℝ → ℂ} {I : Set ℝ} {Z : Event → ℝ}

theorem carrier_dy (he : 0 < e) (he' : e ≤ 1/10) (hy : y ∈ bands e)
    (hs : ContDiff ℝ ∞ u) (hj : Band.JetBound e u 1 K) :
    |deriv (fun z => firstWave u (x,z)) y| ≤ 2*K := by
  have hd : y ∈ domain e := hy.elim Or.inr Or.inl
  have hu := (hs.differentiable (by simp) y).hasDerivAt
  have hv : ‖deriv u y‖ ≤ K := by
    obtain ⟨w,hw,heq⟩ := hj
    have h₁ := deriv_component _ _ (domain_geometry he he').1 w (n := 0) (by decide) hd
    have h₂ : HasDerivWithinAt u (value 1 w y) (domain e) y :=
      h₁.congr heq.symm (heq hd).symm
    have h₃ := (domain_geometry he he').2 y hd
    rw [← hu.hasDerivWithinAt.derivWithin h₃,h₂.derivWithin h₃]
    exact (value_le _ _ _).trans ((norm_component_le _ _ _ _).trans hw)
  have h₀ : HasDerivAt (fun z => firstWave u (x,z))
      (-2 * (phase x * deriv u y).re) y :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hu.const_mul (phase x))).const_mul _
  rw [h₀.deriv,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) zero_le_two
  rwa [norm_mul,norm_phase,one_mul]

theorem carrier_dx (x y : ℝ) (u : ℝ → ℂ) (hu : ‖u y‖ ≤ 1) :
    |deriv (fun z => firstWave u (z,y)) x| ≤ 2 := by
  have hd := (((hasDerivAt_id' x).ofReal_comp.mul_const Complex.I).cexp.mul_const (u y))
  have he : HasDerivAt (fun z => firstWave u (z,y))
      (-2 * (phase x * Complex.I * u y).re) x := by
    refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd).const_mul (-2:ℝ)).congr_deriv ?_
    simp [phase]
  rw [he.deriv,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine mul_le_of_le_one_right zero_le_two ((Complex.abs_re_le_norm _).trans ?_)
  rwa [norm_mul,norm_mul,norm_phase,Complex.norm_I,one_mul,one_mul]

/-- The three local errors are expressed in physical coordinates, with
one horizontal and one vertical derivative of the remainder. -/
def carrierError (e : ℝ) (I : Set ℝ) (lam : ℝ → ℝ) (Z : Event → ℝ)
    (u : ℝ → ℂ) (t X r E : ℝ) : Prop :=
  ∀ y ∈ bands e,
    let x := lam t * X
    let F := fderivWithin ℝ Z (shape I (bands e)) ((t,x),y)
    |Z ((t,x),y)-r*firstWave u (x,y)| ≤ E ∧
    |F ((0,0),1)-r*deriv (fun z => firstWave u (x,z)) y| ≤ E ∧
    |lam t*F ((0,1),0)-r*(lam t*deriv (fun z => firstWave u (z,y)) x)| ≤ E

def localCost (M K : ℝ) := 4+2*K+2*M

theorem localCost_ge (hM : 0 ≤ M) (hK : 0 ≤ K) : 1 ≤ localCost M K := by
  unfold localCost
  linarith

theorem carrier_sum {a b z : ℝ} (h : |a-r*b| ≤ z) (hb : |b| ≤ D-1)
    (hr : 0 ≤ r) (hE : 0 ≤ E) (hD : 1 ≤ D) (hz : z ≤ r+E) :
    |a| ≤ D*(r+E) := by
  have hh := (abs_sub_abs_le_abs_sub a (r*b)).trans h
  rw [abs_mul,abs_of_nonneg hr] at hh
  linarith only [hh,hz,mul_le_mul_of_nonneg_left hb hr,
    mul_le_mul_of_nonneg_right hD hE]

theorem carrier_norm (he : 0 < e) (he' : e ≤ 1/10)
    (h : Band.SmoothWave e φ (α-1) f μ u) (hj : Band.JetBound e u 1 K)
    (hM : |lam t| ≤ M) (hr : 0 ≤ r) (hE : 0 ≤ E) (hη : η ≤ r+E)
    (hz : carrierError e I lam Z u t X r η) :
    size e lam Z t X (localCost M K*(r+E)) ∧
    slope e I lam Z t X (localCost M K*(r+E)) ∧
    horizontal e I lam Z t X (localCost M K*(r+E)) := by
  have hm := (abs_nonneg _).trans hM
  have hk := hj.nonneg
  have hd := localCost_ge hm hk
  refine ⟨fun y hy => ?_,fun y hy => ?_,fun y hy => ?_⟩
  · refine carrier_sum (hz _ hy).1 ?_ hr hE hd hη
    have hh := firstWave_bound u (lam t*X) y
    unfold localCost
    linarith only [hh,h.upper y (hy.elim Or.inr Or.inl),hk,hm]
  · rw [Real.norm_eq_abs]
    refine carrier_sum (hz _ hy).2.1 ?_ hr hE hd hη
    unfold localCost
    linarith only [carrier_dy (x := lam t*X) he he' hy h.smooth hj,hm]
  refine carrier_sum (hz _ hy).2.2 ?_ hr hE hd hη
  rw [abs_mul]
  refine (mul_le_mul hM (carrier_dx _ _ u (h.upper _ (hy.elim Or.inr Or.inl)))
    (abs_nonneg _) hm).trans ?_
  unfold localCost
  linarith only [hk]

end GsqgSingular.MovingProfile
end
