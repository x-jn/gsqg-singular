/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffPropagateOrder
public import GsqgSingular.SharpTrainAnnulus

@[expose] public section

/-! # Explicit size of the real-order embedding constant -/

noncomputable section
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.OffCenter.Order

open Galerkin LogTriad UniformDecay

open SharpTrain
open scoped Real

/-- A primitive for the decreasing majorant furnished by the annulus
estimate. It agrees with the identity up to the additive lattice error. -/
private def primitive (u x : ℝ) : ℝ :=
  min x annulusError + (1 - Real.exp (-u * max (x-annulusError) 0)) / u

private theorem split_mass (x : ℝ) :
    min x annulusError + max (x-annulusError) 0 = x := by
  rcases le_total x annulusError with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
    ring

private theorem step {u x y : ℝ} (hu : 0 < u) (hxy : x ≤ y) :
    (y-x) * Real.exp (-u * max (y-annulusError) 0) ≤ primitive u y - primitive u x := by
  let X := max (x-annulusError) 0
  let Y := max (y-annulusError) 0
  have hs : y-x = min y annulusError - min x annulusError + (Y-X) := by
    unfold X Y
    linarith only [split_mass x,split_mass y]
  have h₁ : (min y annulusError - min x annulusError) * Real.exp (-u * Y) ≤
      min y annulusError - min x annulusError :=
    mul_le_of_le_one_right (sub_nonneg.mpr (min_le_min hxy le_rfl))
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le)
        (le_max_right _ _)))
  have h₂ : (Y-X) * Real.exp (-u*Y) ≤
      (1 - Real.exp (-u*Y)) / u - (1 - Real.exp (-u*X)) / u := by
    rw [← sub_div,le_div_iff₀ hu]
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u*(Y-X))) (Real.exp_pos (-u*Y)).le
    rw [← Real.exp_add,show u*(Y-X) + -u*Y = -u*X by ring] at he
    linarith only [he]
  change (y-x) * Real.exp (-u*Y) ≤
    (min y annulusError + (1 - Real.exp (-u*Y)) / u) -
    (min x annulusError + (1 - Real.exp (-u*X)) / u)
  rw [hs,add_mul]
  linarith only [h₁,h₂]

private theorem lattice_term {ε y : ℝ} (hε : 0 < ε) {k : Mode} (hk : 1 ≤ freq k)
    (hy : y ≤ 2 * π * Real.log (freq k) + annulusError) :
    (1 + freq k ^ 2) ^ (-(1 + ε)) ≤
      1 / freq k ^ 2 * Real.exp (-(ε/π) * max (y-annulusError) 0) := by
  have hq := zero_lt_one.trans_le hk
  have hq₂ : 0 < freq k ^ 2 := by positivity
  have hgap : max (y-annulusError) 0 ≤ π * Real.log (freq k ^ 2) := by
    rw [Real.log_pow,Nat.cast_ofNat]
    refine max_le ?_ (mul_nonneg Real.pi_pos.le (mul_nonneg (by norm_num)
      (Real.log_nonneg hk)))
    linarith only [hy]
  have hgap' : -(ε * Real.log (freq k ^ 2)) ≤ -(ε/π) * max (y-annulusError) 0 := by
    rw [neg_mul,neg_le_neg_iff]
    refine (mul_le_mul_of_nonneg_left hgap (div_nonneg hε.le Real.pi_pos.le)).trans_eq ?_
    rw [← mul_assoc,div_mul_cancel₀ _ Real.pi_pos.ne']
  rw [Real.rpow_def_of_pos (by positivity)]
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right
    (Real.log_le_log hq₂ (le_add_of_nonneg_left zero_le_one))
    (neg_nonpos.mpr (by positivity : 0 ≤ 1 + ε)))).trans ?_
  rw [show Real.log (freq k ^ 2) * -(1 + ε) =
      -Real.log (freq k ^ 2) + -(ε * Real.log (freq k ^ 2)) by ring,
    Real.exp_add,Real.exp_neg,Real.exp_log hq₂,one_div]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hgap') (by positivity)

/-- Remove a largest remaining frequency. The new term is paid for
by the jump of the primitive between successive cumulative masses. -/
private theorem finite_lattice {ε : ℝ} (hε : 0 < ε) (F : Finset Mode) (h₀ : 0 ∉ F) :
    ∑ k ∈ F, (1 + freq k ^ 2) ^ (-(1 + ε)) ≤
      primitive (ε/π) (∑ k ∈ F, 1 / freq k ^ 2) := by
  induction F using Finset.strongInductionOn
  rename_i F ih
  rcases F.eq_empty_or_nonempty with h|h
  · rw [h,Finset.sum_empty,Finset.sum_empty]
    simp [primitive,min_eq_left annulusError_pos.le,
      max_eq_right (neg_nonpos.mpr annulusError_pos.le)]
  obtain ⟨k,hk,hmax⟩ := F.exists_max_image freq h
  have hone (p : Mode) (hp : p ∈ F) : 1 ≤ freq p :=
    one_le_freq (fun he => h₀ (he ▸ hp))
  have ha := SharpTrain.annulus zero_lt_one (hone k hk) F hone hmax
  rw [Real.log_one,sub_zero] at ha
  have h₁ := lattice_term hε (hone k hk) ha
  have h₂ := ih _ (Finset.erase_ssubset hk) (fun h' => h₀ (Finset.mem_erase.mp h').2)
  have hw : ∑ p ∈ F.erase k, 1 / freq p ^ 2 =
      (∑ p ∈ F, 1 / freq p ^ 2) - 1 / freq k ^ 2 := Finset.sum_erase_eq_sub hk
  have hg : ∑ p ∈ F.erase k, (1 + freq p ^ 2) ^ (-(1 + ε)) =
      (∑ p ∈ F, (1 + freq p ^ 2) ^ (-(1 + ε))) -
        (1 + freq k ^ 2) ^ (-(1 + ε)) := Finset.sum_erase_eq_sub hk
  have hs := step (div_pos hε Real.pi_pos)
    (hw.trans_le (sub_le_self _ (by positivity)))
  rw [show (∑ p ∈ F, 1 / freq p ^ 2) - (∑ p ∈ F.erase k, 1 / freq p ^ 2) =
    1 / freq k ^ 2 by rw [hw,sub_sub_cancel]] at hs
  linarith only [h₁,h₂,hg,hs]

/-- A lattice bound with the continuum coefficient π on the singular
term. It holds uniformly as the gap approaches zero. -/
theorem embedding_square_le {β μ : ℝ} (hμ : 1 + β < μ) :
    embedding β μ ^ 2 ≤ 1 + annulusError + π / (μ - (1 + β)) := by
  let ε := μ - (1 + β)
  have hε : 0 < ε := sub_pos.mpr hμ
  have he : β - μ = -(1+ε) := by unfold ε; ring
  have hp (x : ℝ) : primitive (ε/π) x ≤ annulusError + π / ε := by
    unfold primitive
    refine add_le_add (min_le_right _ _) ((div_le_div_of_nonneg_right
      (sub_le_self _ (Real.exp_pos _).le) (div_nonneg hε.le Real.pi_pos.le)).trans_eq ?_)
    rw [one_div,inv_div]
  have hsum : 0 ≤ ∑' k : Mode, (1 + freq k ^ 2) ^ (β - μ) :=
    tsum_nonneg fun _ => by positivity
  rw [embedding_eq,Real.sq_sqrt hsum]
  apply (embedding_summable hμ).tsum_le_of_sum_le
  intro F
  simp_rw [he]
  by_cases hz : 0 ∈ F
  · have hb := (finite_lattice hε (F.erase 0) (Finset.notMem_erase _ _)).trans (hp _)
    rw [Finset.sum_erase_eq_sub hz,freq_zero,zero_pow (by decide : 2 ≠ 0),add_zero,Real.one_rpow] at hb
    change _ ≤ 1 + annulusError + π / ε
    linarith only [hb]
  · have hb := (finite_lattice hε F hz).trans (hp _)
    change _ ≤ 1 + annulusError + π / ε
    linarith only [hb]

end GsqgSingular.OffCenter.Order
