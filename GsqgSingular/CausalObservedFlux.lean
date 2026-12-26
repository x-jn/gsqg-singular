/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedCurvatureRows
public import GsqgSingular.CausalObservedDifferentiable
public import GsqgSingular.CausalObservedTraceInverse
public import GsqgSingular.StripLimitRows
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

@[expose] public section

/-!
# Circulation on an off-centre square

The derivative of an arbitrarily thin layer need not be small on
the square. Its integral there costs only the perimeter times the
size of its velocity. This avoids estimating the area of an advected
core or assuming pointwise separation of the next layer.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.Causal.Observed.EndMap

open Scales Terminal
local instance : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩

variable {r A D b P : ℝ} {v : Velocity} {w : Point → Point} {x : Point} {i : ℕ}

def square (r : ℝ) : Set Point := Icc (5*r,5*r) (6*r,6*r)

theorem square_compact (r : ℝ) : IsCompact (square r) := isCompact_Icc

theorem square_area (hr : 0 < r) : volume.real (square r) = r^2 := by
  have he : square r = Icc (5*r) (6*r) ×ˢ Icc (5*r) (6*r) := by
    ext y
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,
      fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩
  rw [he,Measure.volume_eq_prod,measureReal_prod_prod,
    Real.volume_real_Icc_of_le (by linarith)]
  ring

theorem square_norm (hr : 0 < r) (hx : x ∈ square r) :
    4*r ≤ ‖x‖ ∧ ‖x‖ ≤ 6*r := by
  obtain ⟨⟨hx₁,hx₂⟩,hx₃,hx₄⟩ := hx
  change 5*r ≤ x.1 at hx₁
  change 5*r ≤ x.2 at hx₂
  change x.1 ≤ 6*r at hx₃
  change x.2 ≤ 6*r at hx₄
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ x.1),
    abs_of_nonneg (by linarith : 0 ≤ x.2)]
  exact ⟨(show 4*r ≤ x.1 by linarith).trans (le_max_left _ _),max_le hx₃ hx₄⟩

theorem square_cell (hr : 0 < r) (hp : 6*r ≤ π) (hx : x ∈ square r) : x ∈ cell := by
  have hn := (square_norm hr hx).2.trans hp
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hn
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  exact ⟨⟨(abs_le.mp h₁).1,(abs_le.mp h₂).1⟩,(abs_le.mp h₁).2,(abs_le.mp h₂).2⟩

theorem square_off (hr : 0 < r) (hp : 6*r ≤ π) (hx : x ∈ square r) : x ∉ range lattice := by
  intro h
  have hz := projection_norm (square_cell hr hp hx)
  rw [(Quotient.project_zero_iff x).mpr h,norm_zero] at hz
  linarith only [hz,(square_norm hr hx).1,hr]

theorem rotation_continuous (hw : ContDiff ℝ 1 w) : Continuous (rotation w) :=
  Shear.continuous_curl.comp (hw.continuous_fderiv one_ne_zero)

theorem local_circulation (hr : 0 < r) (hw : Continuous w)
    (hd : ∀ y ∈ square r, DifferentiableAt ℝ w y)
    (hI : IntegrableOn (rotation w) (square r))
    (h : ∀ y ∈ square r, ‖w y‖ ≤ A) :
    |∫ y in square r, rotation w y| ≤ 4*A*r := by
  let f := fun y => -(w y).2
  let g := fun y => (w y).1
  let F := fun y => -((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ w y))
  let G := fun y => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ w y)
  have hf (y) (hy : y ∈ square r) : HasFDerivAt f (F y) y := (hd y hy).hasFDerivAt.snd.neg
  have hg (y) (hy : y ∈ square r) : HasFDerivAt g (G y) y := (hd y hy).hasFDerivAt.fst
  have he : (fun y => F y (1,0) + G y (0,1)) = rotation w := by
    funext y
    exact (add_comm _ _).trans (sub_eq_add_neg _ _).symm
  have hi : IntegrableOn (fun y => F y (1,0) + G y (0,1)) (square r) := by
    rw [he]
    exact hI
  have hb := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g F G (5*r,5*r) (6*r,6*r)
    ⟨by dsimp; linarith,by dsimp; linarith⟩ hw.snd.neg.continuousOn
      hw.fst.continuousOn
        (fun y hy => hf y ⟨⟨hy.1.1.le,hy.2.1.le⟩,hy.1.2.le,hy.2.2.le⟩)
        (fun y hy => hg y ⟨⟨hy.1.1.le,hy.2.1.le⟩,hy.1.2.le,hy.2.2.le⟩) hi
  have h₀ : 5*r ≤ 6*r := by linarith
  have h₁ (s : ℝ) (hs : s ∈ Icc (5*r) (6*r)) : |∫ y in 5*r..6*r, f (s,y)| ≤ A*r := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := A) ?_).trans_eq ?_
    · intro y hy
      rw [uIoc_of_le h₀] at hy
      rw [show f (s,y) = -(w (s,y)).2 from rfl,norm_neg]
      exact (norm_snd_le _).trans (h _ ⟨⟨hs.1,hy.1.le⟩,hs.2,hy.2⟩)
    rw [show 6*r-5*r = r by ring,abs_of_pos hr]
  have h₂ (s : ℝ) (hs : s ∈ Icc (5*r) (6*r)) : |∫ y in 5*r..6*r, g (y,s)| ≤ A*r := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := A) ?_).trans_eq ?_
    · intro y hy
      rw [uIoc_of_le h₀] at hy
      exact (norm_fst_le _).trans (h _ ⟨⟨hy.1.le,hs.1⟩,hy.2,hs.2⟩)
    rw [show 6*r-5*r = r by ring,abs_of_pos hr]
  rw [square,← he,hb]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (h₁ (5*r) (left_mem_Icc.mpr h₀)),abs_le.mp (h₁ (6*r) (right_mem_Icc.mpr h₀)),
    abs_le.mp (h₂ (5*r) (left_mem_Icc.mpr h₀)),abs_le.mp (h₂ (6*r) (right_mem_Icc.mpr h₀))]

theorem circulation (hr : 0 < r) (hw : ContDiff ℝ 1 w) (h : ∀ y, ‖w y‖ ≤ A) :
    |∫ y in square r, rotation w y| ≤ 4*A*r :=
  local_circulation hr hw.continuous (fun y _ => hw.differentiable one_ne_zero y)
    ((rotation_continuous hw).continuousOn.integrableOn_compact (square_compact _)) (fun y _ => h y)

def Lower (b P : ℝ) (v : Velocity) : Prop :=
  ∃ κ > 0, ∀ᶠ i in atTop, κ * H b i * tube b i ^ 2 ≤
    ∫ x in square (tube b i), rotation (v P) x

theorem Lower.scale {a S : ℝ} (ha : 0 < a) (he : a*P = S) (h : Lower b S v) :
    Lower b P (fun t => a • v (a*t)) := by
  obtain ⟨κ,hκ,h⟩ := h
  refine ⟨a*κ,mul_pos ha hκ,?_⟩
  filter_upwards [h] with i hi
  have hh : rotation (a • v (a*P)) = fun y => a * rotation (v S) y := by
    rw [he]
    funext y
    unfold rotation
    rw [fderiv_const_smul_field]
    exact Shear.curl_smul a _
  rw [hh,integral_const_mul,mul_assoc a,mul_assoc a]
  exact mul_le_mul_of_nonneg_left hi ha.le

end GsqgSingular.Causal.Observed.EndMap
