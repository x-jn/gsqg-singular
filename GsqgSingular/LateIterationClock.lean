/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphParametric
public import GsqgSingular.LateGraphUniform
public import GsqgSingular.PacketBudgetInterval
public import GsqgSingular.TrialChoiceClock

@[expose] public section

/-!
# A concrete family of admissible moving intervals

This is a nonemptiness test for the packet estimates. The affine
function below is a coefficient of the graph problem. It is not
asserted to be a velocity field solving the two-dimensional equation.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration.Example
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open FirstScale (duration duration_bounds)
open Hyperplane (scaleQ scaleQ_large scaleQ_tendsto)
open StripTimes PacketBudget

variable {Q f S E c₀ L l : ℝ}

theorem affine (hQ : 2 ≤ Q) (hf : 0 < f) (h₁ : f+2 ≤ Q)
    (hE : 3 ≤ E) (hS : 2*S < Q) :
    TimeChange.Evolution (-(Q^2)) Q S f E (fun _ => f)
      (fun t => Q^(-3:ℝ) * (1-t)) := by
  have hq : 1 ≤ Q := by linarith
  have hq' := zero_lt_one.trans_le hq
  have hq₂ : Q ≤ Q^2 := by nlinarith
  let d := Q^(-3:ℝ)
  have hd : 0 < d := Real.rpow_pos_of_pos hq' _
  have hd' : d ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq (by norm_num)
  have hB (t : ℝ) (ht : -(Q^2) ≤ t) : d * (1-t) ≤ 1 := by
    have hh : d = (Q^3)⁻¹ := by
      unfold d
      rw [Real.rpow_neg hq'.le,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    rw [hh,inv_mul_eq_div,div_le_iff₀ (pow_pos hq' _),one_mul]
    have h₂ := mul_le_mul_of_nonneg_right hQ (sq_nonneg Q)
    nlinarith only [ht,h₂,hq,hq₂]
  refine ⟨hE,by linarith only [hS,hq₂],by simp only [abs_neg,abs_of_nonneg (sq_nonneg Q),le_refl],rfl,
    fun t ht => ⟨hf,mul_pos hd (sub_pos.mpr (ht.2.trans_lt zero_lt_one))⟩,?_,?_,?_,?_⟩
  · refine ⟨0,⟨d,hd.le⟩,LipschitzOnWith.of_dist_le_mul (fun _ _ _ _ => by simp),
      LipschitzOnWith.of_dist_le_mul ?_⟩
    intro u _ v _
    rw [Real.dist_eq,Real.dist_eq]
    change |d*(1-u) - d*(1-v)| ≤ d * |u-v|
    rw [← mul_sub,show 1-u-(1-v) = v-u by ring,abs_mul,abs_of_pos hd]
    simpa only [abs_sub_comm v u] using le_refl (d * |u-v|)
  · exact ⟨fun _ _ _ _ _ => le_rfl,fun _ _ _ _ huv =>
      mul_le_mul_of_nonneg_left (sub_le_sub_left huv _) hd.le⟩
  · refine Eventually.of_forall fun t ht => ?_
    have hderiv : HasDerivAt (fun s => d*(1-s)) (-d) t := by
      simpa only [mul_neg,mul_one] using! (((hasDerivAt_id' t).const_sub 1).const_mul d)
    refine ⟨0,-d,(hasDerivAt_const t f).hasDerivWithinAt,
      hderiv.hasDerivWithinAt,le_rfl,by simpa only [neg_neg] using le_refl d,?_⟩
    have he : Q ≤ Q^E := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hq (show (1:ℝ) ≤ E by linarith)
    change f + d*(1-t) + |(0:ℝ)| + |-d| ≤ _
    rw [abs_zero,abs_neg,abs_of_pos hd]
    linarith only [he,h₁,hB t ht.1,hd']
  · intro t ht
    rw [sub_self,abs_zero,zero_add]
    have hg : 1-t ≤ Q^2 := by nlinarith only [ht.1,hS,hQ]
    calc
      _ ≤ d * Q^2 := mul_le_mul_of_nonneg_left hg hd.le
      _ = Q^(-1:ℝ) := by
        unfold d
        rw [← Real.rpow_natCast Q 2,← Real.rpow_add hq']
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq (by norm_num)

theorem room (I : LateGraph.Range) :
    ∀ᶠ L : ℝ in atTop, ∀ f ∈ Icc I.lo I.hi, ∀ c₀ ∈ Ioc (0:ℝ) 1,
      2 ≤ scaleQ L ∧ f+2 ≤ scaleQ L ∧ 2*duration c₀ f L < scaleQ L := by
  filter_upwards [scaleQ_large 42,scaleQ_tendsto.eventually_ge_atTop 2,
    scaleQ_tendsto.eventually_ge_atTop (I.hi+2),eventually_gt_atTop (2/I.lo)]
    with L hQ h₂ h₁ hL f hf c₀ hc
  refine ⟨h₂,(add_le_add hf.2 (le_refl 2)).trans h₁,?_⟩
  have hp := I.pos
  have h₀ : 0 < L := lt_trans (by positivity) hL
  have hu := (duration_bounds h₀ hc.1 hp hf.1 hf.2).2
  calc
    _ ≤ 2 * (L^41 / I.lo) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact hu.trans (div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (pow_pos h₀ _).le hc.2) hp.le)
    _ = 2 / I.lo * L^41 := by ring
    _ < L * L^41 := mul_lt_mul_of_pos_right hL (pow_pos h₀ _)
    _ = L^42 := (pow_succ' L 41).symm
    _ ≤ _ := hQ

def AffineClock (A : Motion (nextScale l) E) : Prop :=
  A.s = -(q l ^ 2) ∧ A.lam = (fun _ => A.f) ∧ A.B = fun s => q l ^ (-3:ℝ)*(1-s)

theorem motion (I : LateGraph.Range) (hE : 3 ≤ E) :
    ∀ᶠ l : ℝ in atTop, ∀ f ∈ Icc I.lo I.hi, ∀ c₀ ∈ Ioc (0:ℝ) 1,
      ∃ A : Motion (nextScale l) E, A.f = f ∧ A.c₀ = c₀ ∧ AffineClock A := by
  filter_upwards [tendsto_next.eventually (room I),tendsto_next.eventually_ge_atTop 1]
    with l h hL f hf c₀ hc
  obtain ⟨hQ,hh,hS⟩ := h f hf c₀ hc
  have hp := I.pos.trans_le hf.1
  exact ⟨⟨_,c₀,f,_,_,hL,hc,hp,affine hQ hp hh hE hS⟩,rfl,rfl,rfl,rfl,rfl⟩

end GsqgSingular.LateIteration.Example
