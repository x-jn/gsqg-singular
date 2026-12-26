/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.PropagatorGenerator

@[expose] public section

/-!
# Total-order bounds for the linear graph potential

The frequency κ in the Green kernel can differ from the frequency k in
the norm. A derivative of order j in the vertical direction only uses
the input rows of order at most j. The constants are uniform in κ.
-/

noncomputable section
open Set
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.VerticalJet Propagator

variable {α ε Q B κ ω k : ℝ} {φ : ℝ → ℝ} {m j : ℕ} (w : StripProfile α ε φ)

set_option maxHeartbeats 550000

theorem row_bound (hω : 0 ≤ ω) (k : ℝ) (hQ : 0 ≤ Q)
    (u : Jet (domain ε) m) (hj : j ≤ m) :
    P ω k ^ (m-j) * rowBound Q u j ≤ 2^m*Q * ((m:ℝ)+1) * A ω k u := by
  have ha : 0 ≤ A ω k u := A_nonneg hω _ _
  rw [rowBound,mul_left_comm,Finset.mul_sum,mul_assoc (2^m*Q)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.sum_le_sum (g := fun _ => A ω k u) ?_).trans ?_
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact component_le_A hω k u (by omega : i+(m-j) ≤ m)
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hj) ha

def kernelCost (α Q : ℝ) (m : ℕ) := ((m:ℝ)+1)^2 * greenMass (α-1) * (2^m*Q)

theorem kernel_bound (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (hω : 0 ≤ ω) (k κ : ℝ) (u : Jet (domain ε) m) :
    A ω k (w.kernel m κ u) ≤ kernelCost α Q m * A ω k u := by
  have hQ := (hp.profile (Nat.zero_le m)).nonneg
  have hc := greenMass_nonneg w.range
  have hi (i : Fin (m+1)) : P ω k ^ (m-i.val) * ‖coord (domain ε) m i (w.kernel m κ u)‖ ≤
      greenMass (α-1) * (2^m*Q * ((m:ℝ)+1) * A ω k u) := by
    have hj := Nat.le_of_lt_succ i.isLt
    have hb : ‖coord (domain ε) m i (w.kernel m κ u)‖ ≤ greenMass (α-1)*rowBound Q u i.val := by
      refine (ContinuousMap.norm_le _ (by unfold rowBound; positivity)).mpr fun y => ?_
      change ‖coord (domain ε) m i (w.kernelLinear m κ u) y‖ ≤ _
      rw [w.kernelLinear_coord hp]
      exact green_bound w.range _ _
        ((profileProduct_regular hp w.width w.thin u).1.continuous_iteratedDeriv i.val
          (Nat.cast_le.mpr hj)) (profileProduct_bound hp w.width w.thin u _ hj)
    refine (mul_le_mul_of_nonneg_left hb (pow_nonneg (P_nonneg hω k) _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (row_bound hω k hQ u hj) hc
  unfold A at hi ⊢
  refine (Finset.sum_le_sum fun i _ => hi i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold kernelCost
  push_cast
  ring

def mode (m : ℕ) (κ B : ℝ) : Jet (domain ε) m →L[ℂ] Jet (domain ε) m :=
  w.kernel m κ - prodCLM (domain ε) m (w.velocity m B)

theorem mode_continuous (m : ℕ) :
    Continuous (fun p : ℝ × ℝ => mode w m p.1 p.2) :=
  ((w.continuous_kernel m).comp continuous_fst).sub
    ((prodCLM (domain ε) m).continuous.comp ((w.continuous_velocity m).comp continuous_snd))

theorem mode_apply (κ B : ℝ) (u : Jet (domain ε) m) (y : domain ε) :
    coord (domain ε) m 0 (mode w m κ B u) y =
      GraphKernel.frozen α φ κ (value 0 u) y - ↑(B*y.val) * value 0 u y := by
  have hu : value 0 u y = coord _ m 0 u y := by
    rw [value,Compactness.rep_of_mem _ y.property,component_eq _ _ (Nat.zero_le m)]
    rfl
  rw [mode,sub_apply,map_sub,sub_apply,w.kernel_apply,kernelJet_apply,
    coord_zero_prod,mul_apply,w.velocity_apply,GraphKernel.frozen,hu]
  unfold profileProduct signedProfile
  push_cast
  ring

def modeCost (m : ℕ) (Q B : ℝ) := kernelCost α Q m +
  2^(m+1)*(‖w.shearJet m‖+‖w.heightJet m‖)*(1+B)

theorem modeCost_nonneg (hQ : 0 ≤ Q) (hB : 0 ≤ B) (m : ℕ) : 0 ≤ modeCost w m Q B := by
  have hc := greenMass_nonneg w.range
  unfold modeCost kernelCost
  positivity

theorem modeCost_mono (h : B ≤ κ) (Q : ℝ) (m : ℕ) : modeCost w m Q B ≤ modeCost w m Q κ :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (by positivity))

theorem mode_bound (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (hω : 0 ≤ ω) (k κ : ℝ) (hB : 0 ≤ B) (u : Jet (domain ε) m) :
    A ω k (mode w m κ B u) ≤ modeCost w m Q B * A ω k u := by
  have ha := A_nonneg hω k u
  have hg := A_prod hω 0 k (w.velocity m B) u
  rw [zero_add,A_zero_freq] at hg
  rw [mode,sub_apply,sub_eq_add_neg,modeCost,add_mul]
  refine (A_add hω _ _ _).trans (add_le_add (kernel_bound w hp hω k κ u) ?_)
  rw [← neg_one_smul ℂ (prodCLM (domain ε) m (w.velocity m B) u),A_smul,norm_neg,norm_one,one_mul]
  refine hg.trans (mul_le_mul_of_nonneg_right ?_ ha)
  rw [mul_assoc (2^(m+1):ℝ)]
  exact mul_le_mul (sub_le_self _ zero_le_one) (w.velocity_norm_le _ hB)
    (norm_nonneg _) (by positivity)

end GsqgSingular.GraphLevel.Lattice
