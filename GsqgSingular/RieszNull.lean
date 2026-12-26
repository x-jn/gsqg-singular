/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszFixedEdge
public import GsqgSingular.MonotoneBandGroundPoint

@[expose] public section

/-!
# Quadratic error from testing the shifted zero mode on the original ground state
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped RealInnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Scales Profile Space kc)
open Band.Hilbert (Bilin Symm)

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem null_comparison {A B : Bilin E} {v y e : E} {d g p : ℝ}
    (hs : Symm A) (ht : Symm B) (hv : ‖v‖ = 1) (ha : ∀ x, A v x = 0)
    (hy : ⟪e,y⟫ = 1) (hb : ∀ x, B y x = 0)
    (hd : 0 < d) (hgap : ∀ x, d*‖x‖^2 ≤ B x x+g*⟪e,x⟫^2)
    (hp : 0 ≤ p) (h : ∀ x, |B x x - A x x| ≤ p*‖x‖^2) :
    |B v v| ≤ p^2 / d := by
  let w := v - ⟪e,v⟫ • y
  have he : ⟪e,w⟫ = 0 := by
    rw [show w = v - ⟪e,v⟫ • y from rfl,inner_sub_right,real_inner_smul_right,hy,mul_one,
      sub_self]
  have h₁ : B w w = B v w := by
    change B (v - ⟪e,v⟫ • y) w = _
    rw [Band.Hilbert.sub_left,Band.Hilbert.smul_left,hb,mul_zero,sub_zero]
  have h₂ : B v w = B v v := by
    change B v (v - ⟪e,v⟫ • y) = _
    rw [map_sub,Band.Hilbert.smul_right,ht v y,hb,mul_zero,sub_zero]
  have hk := hgap w
  rw [he,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,h₁,h₂] at hk
  have hsy : Symm (B-A) := by
    intro x z
    change B x z - A x z = B z x - A z x
    rw [hs x z,ht x z]
  have hn := (op (B-A)).le_of_opNorm_le (op_norm hsy hp h) v
  rw [hv,mul_one] at hn
  have hw := (real_inner_le_norm (op (B-A) v) w).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg w))
  rw [op_inner] at hw
  change B v w - A v w ≤ _ at hw
  rw [ha,sub_zero,h₂] at hw
  rw [abs_of_nonneg ((mul_nonneg hd.le (sq_nonneg _)).trans hk),le_div_iff₀ hd]
  linarith only [sq_nonneg (p-d*‖w‖),mul_le_mul_of_nonneg_left hk hd.le,
    mul_le_mul_of_nonneg_left hw hd.le]

end

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε b : ℝ}

def OriginVector (ν : Measure ℝ) [IsProbabilityMeasure ν] (q b : ℝ) (v : Space ν) : Prop :=
  ‖v‖ = 1 ∧ (∀ᵐ z ∂ν, 0 < v z) ∧ ∀ x : Space ν, Band.weak ν q b 0 2 v x = 0

theorem origin_exists (s : Scales q R ε) (p : Profile ε ν) :
    ∃ v, OriginVector ν q (kc ν q 0) v := by
  let v := Band.criticalVector s p 0
  have hb : (0:ℝ) ∈ Icc 0 (Band.Bstar ν q) := ⟨le_rfl,(Band.Bstar_pos s p).le⟩
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (Band.criticalVector_ne s p hb)
  refine ⟨‖v‖⁻¹ • v,?_,?_,fun x => ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv),inv_mul_cancel₀ hv.ne']
  · filter_upwards [Lp.coeFn_smul ‖v‖⁻¹ v,Band.criticalVector_bounds s p hb] with z hz hh
    rw [hz,Pi.smul_apply,smul_eq_mul]
    exact mul_pos (inv_pos.mpr hv) ((by norm_num : (0:ℝ)<1/2).trans_le hh.1)
  rw [← Band.formOp_inner s p,map_smul]
  have he : Band.formOp s p (kc ν q 0) 0 2 v = 0 := (Band.criticalVector_spec s p hb).2
  rw [he,smul_zero,inner_zero_left]

theorem OriginVector.D_zero {v : Space ν} (h : OriginVector ν q b v)
    (s : Scales q R ε) (p : Profile ε ν) : Band.D ν q b 0 v = 0 := by
  rw [Band.D,← Band.formOp_self s p,real_inner_comm,Band.formOp_inner]
  exact h.2.2 v

end GsqgSingular.Riesz
