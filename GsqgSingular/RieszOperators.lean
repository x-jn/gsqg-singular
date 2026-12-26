/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszHighGap
public import GsqgSingular.RieszSquared

@[expose] public section

/-!
# Representation of the two periodic blocks by bounded symmetric operators
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped RealInnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Bump Scales Profile density d)
open Band.Hilbert (Bilin Symm invVec invForm)
open Hyperplane (Pair Symmetric ShiftBound)

section Bilinear
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : Bilin E} {M c : ℝ}

def op (A : Bilin E) := InnerProductSpace.continuousLinearMapOfBilin (𝕜:=ℝ) A

theorem op_inner (A : Bilin E) (x y : E) : ⟪op A x,y⟫ = A x y :=
  InnerProductSpace.continuousLinearMapOfBilin_apply _ _ _

theorem op_symm (h : Symm A) : Symmetric (op A) := by
  intro x y
  rw [op_inner,real_inner_comm (op A y) x,op_inner,h x y]

theorem op_norm (hs : Symm A) (hM : 0 ≤ M) (hb : ∀ x, |A x x| ≤ M * ‖x‖^2) :
    ‖op A‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le hM fun x y hx hy => ?_
  change ⟪op A x,y⟫ ≤ M
  rw [op_inner]
  have h₁ := (abs_le.mp (hb (x+y))).2
  have h₂ := (abs_le.mp (hb (x-y))).1
  have hp := parallelogram_law_with_norm ℝ x y
  rw [hx,hy] at hp
  have he : (A x + A y) (x+y) = A x (x+y) + A y (x+y) := rfl
  rw [map_add A x y,he,map_add,map_add,hs y x] at h₁
  rw [Band.Hilbert.sub_left,map_sub,map_sub,hs y x] at h₂
  linarith only [h₁,h₂,congrArg (fun t => M*t) hp]

theorem op_inv (hc : IsCoercive A) (x : E) : invVec hc (op A x) = x := by
  have he := hc.unique_continuousLinearEquivOfBilin (v:=x) (f:=op A x) (op_inner A x)
  rw [he,invVec,ContinuousLinearEquiv.symm_apply_apply]

theorem op_surjective (hc : IsCoercive A) : Function.Surjective (op A) := by
  intro x
  refine ⟨invVec hc x,?_⟩
  exact ext_inner_right ℝ fun y => (op_inner _ _ _).trans (Band.Hilbert.invVec_spec hc x y)

omit [CompleteSpace E] in
theorem op_coercive (hc : 0 < c) (h : ∀ x, c*‖x‖^2 ≤ A x x) : IsCoercive A :=
  ⟨c,hc,fun x => by simpa only [sq,mul_assoc] using h x⟩

theorem coercive_test (hc : 0 < c) (h : ∀ x, c*‖x‖^2 ≤ A x x) (x : E) :
    c * A x x ≤ ‖op A x‖^2 := by
  have h₁ := real_inner_le_norm (op A x) x
  rw [op_inner] at h₁
  have h₂ : c*‖x‖ ≤ ‖op A x‖ := by
    rcases eq_or_ne x 0 with rfl|hx
    · simp
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
    linarith only [h x,h₁]
  linarith only [mul_le_mul_of_nonneg_left h₁ hc.le,
    mul_le_mul_of_nonneg_left h₂ (norm_nonneg (op A x))]

end Bilinear

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {α R ε k δ L c M : ℝ} {n : ℤ} {φ : ℝ → ℝ}

structure Operators (ν : Measure ℝ) [IsProbabilityMeasure ν] (α L k : ℝ) where
  A : Bilin (Space ν)
  K : Bilin (Space ν)
  A_symm : Symm A
  K_symm : Symm K
  A_eq : ∀ x y, A x y = periodicForm ν α L k 2 x y
  K_eq : ∀ x y, K x y = periodicForm ν α L k 0 x y

def MovingBlock.operators {j : ℕ} (M : MovingBlock ν α c j k) :
    Operators ν α (movingLength j k) k :=
  ⟨M.A,M.K,M.A_symm,M.K_symm,M.A_eq,M.K_eq⟩

theorem operators_exist (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π) (hn : n ≠ 0) :
    Nonempty (Operators (density φ) α L (δ*n)) := by
  obtain ⟨A,hs,ha',_⟩ := (image_small ha hu hL hδ hper hn s p
    (by norm_num : |(2:ℝ)-1| ≤ 1)).corrected_form s p.profile (δ*n) 2
  obtain ⟨K,ht,hk',_⟩ := (image_small ha hu hL hδ hper hn s p
    (by norm_num : |(0:ℝ)-1| ≤ 1)).corrected_form s p.profile (δ*n) 0
  exact ⟨⟨A,K,hs,ht,ha',hk'⟩⟩

def Operators.generator (M : Operators ν α L k) :=
  signedGenerator (op M.A) (op M.K) k

theorem operators_uniform (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    ∃ M ≥ 1, ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ*L = 2*π →
      ∀ n : ℤ, 0 < δ*n → ∀ H : Operators (density φ) α L (δ*n),
        ‖op H.A‖ ≤ M ∧ ‖op H.K‖ ≤ M := by
  obtain ⟨D,hD,hd⟩ := periodicForm_uniform s p.profile (by norm_num : (2:ℝ) ∈ Icc 0 2)
  obtain ⟨K,hK,hk⟩ := periodicForm_uniform s p.profile (by norm_num : (0:ℝ) ∈ Icc 0 2)
  have ht := (imageCost_limit ha).const_mul 2
  rw [mul_zero] at ht
  refine ⟨max 1 (max D K),le_max_left _ _,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop (10*π)]
    with L he hL
  intro δ hδ hper n hn H
  have hn' : n ≠ 0 := by rintro rfl; simp at hn
  constructor
  · refine le_trans (b:=D) (op_norm H.A_symm hD.le ?_) ((le_max_left _ _).trans (le_max_right _ _))
    intro x
    rw [H.A_eq]
    exact hd hn.le (le_of_lt he) (image_small ha hu hL hδ hper hn' s p (by norm_num)) x
  refine le_trans (b:=K) (op_norm H.K_symm hK.le ?_) ((le_max_right _ _).trans (le_max_right _ _))
  intro x
  rw [H.K_eq]
  exact hk hn.le (le_of_lt he) (image_small ha hu hL hδ hper hn' s p (by norm_num)) x

theorem Operators.gap (H : Operators ν α L k) (hg : Gap ν α L k c) (hc : 0 < c) :
    squaredGap (op H.A) (op H.K) c (c^2) := by
  have hK (x : Space ν) : c*‖x‖^2 ≤ H.K x x := by
    have h := hg 0 x
    rw [periodicEnergy,← H.A_eq,← H.K_eq,map_zero (H.A 0),
      zero_add,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at h
    exact h
  refine ⟨fun x => (hK x).trans_eq (op_inner _ _ _).symm,fun y => ?_⟩
  have h := hg (op H.K y) 0
  rw [periodicEnergy,← H.A_eq,← H.K_eq,map_zero (H.K 0),
    add_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at h
  rw [op_inner,op_inner]
  exact (le_of_eq (by ring : c^2 * H.K y y = c*(c * H.K y y))).trans
    ((mul_le_mul_of_nonneg_left (coercive_test hc hK y) hc.le).trans h)

theorem MovingBlock.tuned_gap {j : ℕ} (H : MovingBlock ν α c j k) {r g μ : ℝ}
    (hr : 0 < r) (hgap : ∀ x, r * ‖x‖^2 ≤ H.A x x + g * ⟪Band.e ν,x⟫^2)
    (hat : AtRate ν (periodicWeak ν α (movingLength j k) k) μ) :
    squaredGap (op H.A) (op H.K) c (-(μ^2)) := by
  refine ⟨fun x => (H.lower x).trans_eq (op_inner _ _ _).symm,fun y => ?_⟩
  have h := H.pencil_nonnegative hr hgap hat (op H.K y)
  rw [MovingBlock.pencil,Band.Hilbert.shift_apply,Band.Hilbert.invForm_apply,op_inv,
    real_inner_comm (op H.K y) y,op_inner] at h
  rw [op_inner,op_inner]
  linarith only [h]

end GsqgSingular.Riesz
