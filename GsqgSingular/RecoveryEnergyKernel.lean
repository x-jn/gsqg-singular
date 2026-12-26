/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyInput
public import GsqgSingular.OldFieldScale

@[expose] public section

/-!
# The differentiated potential on a local comparison box

This is a bound on the true square kernel, with cutoff derivatives.
For the scalar difference only the zeroth and first local jets are
used. The constant is independent of the cutoff width.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

namespace Geometry
open PV PV.Convolution
variable {f g K : Field} {α C d r A : ℝ} {x : Point} {O : MovingFrame.Mat}

theorem derivative_at (hA : 0 ≤ A)
    (h : ∀ i : Bool, |GlobalEnergy.jet 1 [i] f x| ≤ A) :
    ‖fderiv ℝ f x‖ ≤ 2*A := by
  have h₁ : |fderiv ℝ f x (1,0)| ≤ A := by
    simpa only [GlobalEnergy.jet,GlobalEnergy.step,GlobalEnergy.axis,one_smul] using h false
  have h₂ : |fderiv ℝ f x (0,1)| ≤ A := by
    simpa only [GlobalEnergy.jet,GlobalEnergy.step,GlobalEnergy.axis,one_smul] using h true
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [EnergyUnique.gradient_components]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Real.norm_eq_abs (fderiv ℝ f x (1,0)),
    Real.norm_eq_abs (fderiv ℝ f x (0,1))]
  exact (add_le_add (mul_le_mul (norm_fst_le z) h₁ (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le z) h₂ (abs_nonneg _) (norm_nonneg _))).trans_eq (by ring)

theorem local_modulus (hd : 0 < d) (hA : 0 ≤ A) (hf : ContDiff ℝ 1 f)
    (h : ∀ w : List Bool, w.length ≤ 1 → ∀ y ∈ Metric.closedBall x (2*d),
      |GlobalEnergy.jet 1 w f y| ≤ A) {z : Point} (hz : radius z ≤ 2*d) :
    |f (x-z)-f x| ≤ 2*A * modulus 1 z := by
  have hx : x ∈ Metric.closedBall x (2*d) := Metric.mem_closedBall_self (by positivity)
  have hx' : x-z ∈ Metric.closedBall x (2*d) := by
    rw [Metric.mem_closedBall,dist_comm,dist_eq_norm,sub_sub_cancel]
    exact (norm_le_radius z).trans hz
  rcases le_total (radius z) 1 with h₁|h₁
  · rw [modulus,div_one,min_eq_left h₁,← Real.norm_eq_abs]
    have hL (y : Point) (hy : y ∈ Metric.closedBall x (2*d)) :
        ‖fderiv ℝ f y‖ ≤ 2*A :=
      derivative_at hA (fun i => h [i] le_rfl y hy)
    have hh := (convex_closedBall x (2*d)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hf.differentiable (by simp) y) hL hx hx'
    rw [show x-z-x = -z by abel,norm_neg] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (norm_le_radius z) (by positivity))
  · rw [modulus,div_one,min_eq_right h₁,mul_one,two_mul]
    exact (abs_sub _ _).trans (add_le_add (h [] (by decide) _ hx') (h [] (by decide) _ hx))

def kernelMass (α : ℝ) : ℝ :=
  (1+GlobalEnergy.Cut.shape) * (6 / (α * (α-1)))

theorem square_bound (hα : 1 < α) (hu : α < 2)
    (hd : 0 < d) (ho : ∀ z, radius (O z) = radius z) (i : Bool) :
    Bound (scaled α 1 (mask d O) i) 1 (kernelMass α) ∧
    ∀ z, 2*d < radius z → scaled α 1 (mask d O) i z = 0 := by
  have hs := GlobalEnergy.Cut.valid_square hd ho
  refine ⟨scaled_bound hα hu zero_lt_one hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 i,?_⟩
  intro z hz
  simp [scaled,mask_outer hd ho hz,component]

theorem action_difference (hd : 0 < d) (hA : 0 ≤ A) (hK : Bound K 1 C)
    (h₀ : ∀ z, 2*d < radius z → K z = 0)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (h : ∀ w : List Bool, w.length ≤ 1 → ∀ y ∈ Metric.closedBall x (2*d),
      |GlobalEnergy.jet 1 w (f-g) y| ≤ A) :
    |action K f x - action K g x| ≤ 2*C*A := by
  have hi {q : Field} (hq : ContDiff ℝ 1 q) :=
    compact_action_integrable zero_lt_one hK (by positivity : 0 < 2*d) h₀ hq x
  rw [action,action,← integral_sub (hi hf) (hi hg),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hK.integrable.const_mul (2*A))
    (Eventually.of_forall fun z => ?_)).trans ?_
  · rw [Real.norm_eq_abs,← mul_sub,abs_mul]
    by_cases hz : radius z ≤ 2*d
    · rw [show f (x-z)-f x-(g (x-z)-g x) = (f-g) (x-z) - (f-g) x by
        simp only [Pi.sub_apply]; ring]
      exact (mul_le_mul_of_nonneg_left (local_modulus hd hA (hf.sub hg) h hz)
        (abs_nonneg _)).trans_eq (by unfold PV.Convolution.envelope; ring)
    · simp [h₀ z (lt_of_not_ge hz),PV.Convolution.envelope]
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hK.mass (by positivity : 0 ≤ 2*A)).trans_eq (by ring)


theorem square_difference (hα : 1 < α) (hu : α < 2) (hd : 0 < d)
    (ho : ∀ z, radius (O z) = radius z) (hA : 0 ≤ A)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (h : ∀ w : List Bool, w.length ≤ 1 → ∀ y ∈ Metric.closedBall x (2*d),
      |GlobalEnergy.jet 1 w (f-g) y| ≤ A) :
    ‖squareVelocity α d O f x - squareVelocity α d O g x‖ ≤ 2 * kernelMass α * A := by
  have hh (i : Bool) := action_difference hd hA (square_bound hα hu hd ho i).1
    (square_bound hα hu hd ho i).2 hf hg h
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  exact ⟨hh false,hh true⟩

def localWidth (α b : ℝ) (i : ℕ) := Real.exp (α/100 * √(L b i))
def localCut (α b : ℝ) (i : ℕ) := localWidth α b i ^ (1 - (α-1)/20)
def localZone (α b : ℝ) (i : ℕ) := localCut α b i ^ (3/4:ℝ)

theorem localWidth_pos (α b : ℝ) (i : ℕ) : 0 < localWidth α b i := Real.exp_pos _
theorem localCut_pos (α b : ℝ) (i : ℕ) : 0 < localCut α b i :=
  Real.rpow_pos_of_pos (localWidth_pos _ _ _) _

theorem local_ball {b : ℝ} {i : ℕ} (hx : ‖x‖ + 2 * localCut α b i ≤ 2 * localWidth α b i) :
    Metric.closedBall x (2 * localCut α b i) ⊆ central α b i := by
  intro y hy
  have hy' := (norm_le_norm_sub_add y x).trans (calc
    _ ≤ 2 * localCut α b i + ‖x‖ := add_le_add_left (by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hy) _
    _ ≤ 2 * localWidth α b i := by linarith)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hy'
  exact ⟨⟨(abs_le.mp hy'.1).1,(abs_le.mp hy'.2).1⟩,
    ⟨(abs_le.mp hy'.1).2,(abs_le.mp hy'.2).2⟩⟩

def packetVelocity (α b : ℝ) (i : ℕ) (g : Field) :=
  squareVelocity α (localCut α b i) (ContinuousLinearMap.id ℝ Point) g

theorem local_comparison {b m D δ : ℝ} {e : Point} {i : ℕ}
    (hα : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f)
    (hg : ContDiff ℝ (4:ℕ) g) (hi : Improved α b D m i δ e f g)
    (hx : ‖x‖ + 2 * localCut α b i ≤ 2 * localWidth α b i) :
    ‖packetVelocity α b i (GlobalEnergy.frame δ (MovingFrame.rotation e) f) x -
      packetVelocity α b i g x‖ ≤
        2 * kernelMass α * Real.exp (-19 * Q b (i+1) ^ m) := by
  have hf' : ContDiff ℝ 1 (GlobalEnergy.frame δ (MovingFrame.rotation e) f) :=
    (hf.1.of_le (by simp)).comp (δ • MovingFrame.rotation e).contDiff
  exact square_difference hα hu (localCut_pos _ _ _) (fun _ => rfl) (Real.exp_pos _).le
    hf' (hg.of_le (by norm_num)) (fun w hw y hy => hi.2.1 w (by omega) y (local_ball hx hy))

end Geometry
end GsqgSingular.RecoveryEnergy
