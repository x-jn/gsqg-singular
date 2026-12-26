/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRankOne
public import GsqgSingular.RieszGraphOperator
public import GsqgSingular.RieszInterior

@[expose] public section

/-!
# One fixed correction suffices at all positive lattice frequencies

The odd block remains positive even at the first lattice point. Its
coercivity constant there can shrink quadratically with the frequency.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped RealInnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Scales Bump Profile Space density d gap)
open Band.Hilbert (Bilin rank)
open Hyperplane (Pair Graph FullGraph graphMap energy Symmetric)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {α L δ k R ε g c : ℝ}
  {φ : ℝ → ℝ} {n : ℤ}

def Stabilized (H : Operators ν α L k) (g c : ℝ) : Prop :=
  (∀ x, c*‖x‖^2 ≤ H.K x x) ∧ (∀ x, c*‖x‖^2 ≤ H.A x x + g*⟪Band.e ν,x⟫^2)

theorem stabilized_small (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π) (hk : δ*n ∈ Ioc 0 R)
    (hc : 2*imageCost α L < d (α-1))
    (hw : 2 * (oddPrice α * δ^(α+1)) < Band.oddLow (α-1) R / 2 * (δ*n)^2)
    (H : Operators (density φ) α L (δ*n)) :
    ∃ c > 0, Stabilized H (gap (α-1) R) c := by
  have hb := half_pos (Band.oddLow_pos s.exponent s.Rpos)
  have hlo := mul_pos hb (sq_pos_of_pos hk.1)
  have hn : n ≠ 0 := by rintro rfl; simp at hk
  have hk' : δ*n ∈ Icc 0 R := ⟨hk.1.le,hk.2⟩
  refine ⟨min _ _,lt_min hlo (sub_pos.mpr hc),fun x => ?_,fun x => ?_⟩
  · rw [H.K_eq]
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans ?_
    have he := Band.K_coercive s p.profile (Lp.memLp x) hk' (le_refl 0)
    rw [Band.mass_space,Band.K,Band.Klo] at he
    have hg := periodicForm_diff s p.profile (odd_small ha hu hL hδ hper hn s p) x
    linarith only [he,(abs_le.mp hg).1,mul_le_mul_of_nonneg_right hw.le (sq_nonneg ‖x‖)]
  rw [H.A_eq]
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans ?_
  have he := Band.D_gap s p.profile (Lp.memLp x) hk' (le_refl 0)
  rw [Band.variance,Band.mean_space,Band.mass_space,Band.D] at he
  have hg := periodicForm_diff s p.profile
    (image_small ha hu hL hδ hper hn s p (by norm_num : |(2:ℝ)-1| ≤ 1)) x
  linarith only [he,mul_le_mul_of_nonneg_right s.gap_large (sq_nonneg ‖x‖),
    (abs_le.mp hg).1]

theorem stabilized_high (H : Operators ν α L k) (hg : 0 ≤ g) (h : Gap ν α L k c) :
    Stabilized H g c := by
  constructor
  · intro x
    have hh := h 0 x
    rw [periodicEnergy,← H.A_eq,← H.K_eq,map_zero (H.A 0),zero_add,norm_zero,
      zero_pow (by decide : 2 ≠ 0),zero_add] at hh
    exact hh
  intro x
  have hh := h x 0
  rw [periodicEnergy,← H.A_eq,← H.K_eq,map_zero (H.K 0),add_zero,norm_zero,
    zero_pow (by decide : 2 ≠ 0),add_zero] at hh
  exact hh.trans (le_add_of_nonneg_right (mul_nonneg hg (sq_nonneg _)))

theorem stabilized_lattice (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ*L = 2*π → ∀ n : ℤ, 0 < δ*n →
    ∀ H : Operators (density φ) α L (δ*n), ∃ c > 0, Stabilized H (gap (α-1) R) c := by
  have ht := (imageCost_limit ha).const_mul 2
  rw [mul_zero] at ht
  have hd := Band.d_pos s.exponent
  filter_upwards [ht.eventually (gt_mem_nhds hd),eventually_gt_atTop (10*π),odd_uniform s]
    with L hc hL hw
  intro δ hδ hper n hk H
  rcases le_total (δ*n) R with he|he
  · exact stabilized_small ha hu s p hL hδ hper ⟨hk,he⟩ hc (hw δ hδ hper n hk) H
  exact ⟨_,hd,stabilized_high H s.gap_pos.le (periodic_high ha hu s p hL hδ hper hc.le he)⟩

def Operators.repaired (H : Operators ν α L k) (g : ℝ) :=
  Band.Hilbert.shift H.A (rank (Band.e ν)) g

theorem Operators.repaired_inner (H : Operators ν α L k) (g : ℝ) (x y : Space ν) :
    H.repaired g x y = H.A x y + g*(⟪Band.e ν,x⟫*⟪Band.e ν,y⟫) := by
  rw [repaired,Band.Hilbert.shift_apply,Band.Hilbert.rank_apply]

theorem Operators.repaired_apply (H : Operators ν α L k) (g : ℝ) (x : Space ν) :
    op (H.repaired g) x = op H.A x + (g*⟪Band.e ν,x⟫) • Band.e ν := by
  apply ext_inner_right ℝ
  intro y
  rw [inner_add_left,real_inner_smul_left,op_inner,op_inner,H.repaired_inner,mul_assoc]

theorem Operators.repaired_symm (H : Operators ν α L k) (g : ℝ) :
    Symmetric (op (H.repaired g)) := by
  apply op_symm
  intro x y
  rw [H.repaired_inner,H.repaired_inner,H.A_symm x y,mul_comm ⟪Band.e ν,x⟫]

theorem Stabilized.positive {H : Operators ν α L k} (h : Stabilized H g c) (X : Graph ν) :
    c * ‖X‖^2 ≤ energy (Hyperplane.block (op (H.repaired g)) (op H.K)) X := by
  rw [WithLp.prod_norm_sq_eq_of_L2,mul_add,Hyperplane.block_energy,energy,energy,
    real_inner_comm (op (H.repaired g) X.fst),real_inner_comm (op H.K X.snd),op_inner,op_inner,
    H.repaired_inner,← sq]
  exact add_le_add (h.2 _) (h.1 _)

theorem pair_ext {E : Type*} {x y : Pair E} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  congrArg (WithLp.toLp 2) (show x.ofLp = y.ofLp from Prod.ext h₁ h₂)

theorem Operators.rank_step (H : Operators ν α L k) (g : ℝ) (X : Graph ν) :
    ∃ a : ℝ, signedGenerator (op (H.repaired g)) (op H.K) k X =
      H.generator X + a • (WithLp.toLp 2 (0,Band.e ν) : Graph ν) := by
  refine ⟨-(k*(g*⟪Band.e ν,X.fst⟫)),?_⟩
  apply pair_ext
  · change k • op H.K X.snd = k • op H.K X.snd + _ • (0:Space ν)
    rw [smul_zero,add_zero]
  change k • -(op (H.repaired g) X.fst) = k • -(op H.A X.fst) + _ • Band.e ν
  rw [H.repaired_apply,neg_add,smul_add,smul_neg k (_ • Band.e ν),smul_smul,neg_smul]

def Operators.complex (H : Operators ν α L k) (s : Scales (α-1) R ε)
    (p : Profile ε ν) := complexGraph s p H.generator

theorem Stabilized.alternative {H : Operators ν α L k} (h : Stabilized H g c) (hc : 0 < c)
    (s : Scales (α-1) R ε) (p : Profile ε ν) {z : ℂ} (hz : z.re ≠ 0) :
    z ∈ spectrum ℂ (H.complex s p) ↔
      ∃ f : FullGraph ν, f ≠ 0 ∧ H.complex s p f = z • f := by
  let P := signedGenerator (op (H.repaired g)) (op H.K) k
  have hs := Hyperplane.block_symmetric (H.repaired_symm g) (op_symm H.K_symm)
  have hb := positive_shift hs (Hyperplane.pairRotation _) k hc h.positive z hz
  exact spectral_alternative (complexGraph_bijective s p P z hb)
    (complexGraph_rank s p (H.rank_step g))

end GsqgSingular.Riesz
