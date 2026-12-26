/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphSource
public import GsqgSingular.GraphKernelStrong

@[expose] public section

/-!
# Strong majorants from ordinary higher-order carrier paths

Order 2M+1 is convenient because it includes every horizontal
and vertical derivative in the strong norm. The extraction only
identifies the zeroth component of the given lower-order path.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.Capped (Grid)

variable (p : Scale) {G : Grid} {ε : ℝ} {M : ℕ}

def higher (u : p.Layer G ε M) (v : p.Layer G ε (2*M+1)) : Prop :=
  ∀ i t (y : domain ε), value 0 (p.raw u i t) y = value 0 (p.raw v i t) y

theorem higher_sub {u u' : p.Layer G ε M} {v v' : p.Layer G ε (2*M+1)}
    (h : p.higher u v) (h' : p.higher u' v') : p.higher (u-u') (v-v') := by
  intro i t y
  rw [p.raw_sub,p.raw_sub,sub_apply,sub_apply,
    value_sub,value_sub,Pi.sub_apply,Pi.sub_apply,h,h']

def extra (x : Jet (domain ε) (2*M+1)) : Jet (domain ε) (M+1) :=
  derivativeCLM _ _ (by omega : 0+(M+1) ≤ 2*M+1) x

theorem extra_inclusion (hε : 0 < ε) (hε' : ε ≤ 1/10)
    {u : p.Layer G ε M} {v : p.Layer G ε (2*M+1)}
    (h : p.higher u v) (i : ℤ) (t : p.J) :
    p.raw u i t = derivativeCLM _ (M+1) (by omega : 0+M ≤ M+1) (extra (p.raw v i t)) := by
  obtain ⟨hl,hd⟩ := domain_geometry hε hε'
  refine coord_zero_injective _ _ hl hd (ContinuousMap.ext fun y => ?_)
  have hh := h i t y
  simp only [value,Compactness.rep_of_mem _ y.property,component_eq _ _ (Nat.zero_le _)] at hh
  rw [extra,coord_derivativeCLM,coord_derivativeCLM]
  exact hh

theorem extra_shift (x : Jet (domain ε) (2*M+1)) (j : Fin (M+1)) :
    derivativeCLM _ (M+1) (show j.val+1 ≤ M+1 from j.isLt) (extra x) =
      derivativeCLM _ (2*M+1) (by omega : j.val+1 ≤ 2*M+1) x := by
  refine VerticalJet.ext _ _ fun i => ?_
  rw [extra,coord_derivativeCLM,coord_derivativeCLM,coord_derivativeCLM]
  exact congrArg (fun k => coord _ _ k x) (Fin.ext (Nat.zero_add _))

def highFactor (M : ℕ) := ((M:ℝ)+1) * (1+p.l⁻¹)^M

theorem highFactor_pos (M : ℕ) : 0 < p.highFactor M := by
  have hl := p.freq
  unfold highFactor
  positivity

theorem high_le (k : ℝ) (x : Jet (domain ε) (2*M+1)) :
    GraphKernel.high p.l k (extra x) ≤ p.highFactor M * A p.l k x := by
  have hl := p.freq
  have h (j : Fin (M+1)) : P 1 k ^ M * A p.l k
      (derivativeCLM _ (M+1) (show j.val+1 ≤ M+1 from j.isLt) (extra x)) ≤
      (1+p.l⁻¹)^M * A p.l k x := by
    rw [extra_shift,P,one_mul]
    refine (mul_le_mul_of_nonneg_right (p.P_lower k (le_refl M))
      (A_nonneg p.freq.le _ _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (derivative_le_A hl.le k x (by omega : j.val+1 ≤ 2*M+1) (by omega)) (by positivity)
  rw [GraphKernel.high,GraphKernel.highSum,Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ => h j).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    highFactor,mul_assoc]

def highPrice (v : p.Layer G ε (2*M+1)) (i : ℤ) :=
  p.highFactor M * p.W.envelope (G.freq i) (p.raw v i)

theorem highPrice_nonneg (v : p.Layer G ε (2*M+1)) (i : ℤ) :
    0 ≤ p.highPrice v i :=
  mul_nonneg (p.highFactor_pos _).le (p.W.envelope_nonneg _ _)

theorem highPrice_sum (v : p.Layer G ε (2*M+1)) :
    HasSum (p.highPrice v) (p.highFactor M * ‖v‖) :=
  (p.ordinary v).mul_left _

theorem highPrice_bound (v : p.Layer G ε (2*M+1)) (i : ℤ) (t : p.J) :
    p.W.factor (G.freq i) t *
      GraphKernel.high (p.W.ω t) (G.freq i) (extra (p.raw v i t)) ≤ p.highPrice v i := by
  rw [p.omega_eq]
  refine (mul_le_mul_of_nonneg_left (p.high_le _ _) (p.W.factor_pos _ _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (p.W.le_envelope (G.freq i) (p.raw v i) t) (p.highFactor_pos _).le

theorem highPrice_zero (v : p.Layer G ε (2*M+1)) (i : ℤ) (h : p.raw v i = 0) :
    p.highPrice v i = 0 := by
  rw [highPrice,h,envelope,pack_zero,norm_zero,mul_zero]
end GsqgSingular.FirstGraph.Scale
