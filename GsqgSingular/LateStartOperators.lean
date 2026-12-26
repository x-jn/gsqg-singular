/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartLinear
public import GsqgSingular.LateGraphError
public import GsqgSingular.LateStartFrozen

@[expose] public section

/-!
# The actual linear kernel, its finite-range error, and the principal term
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1300000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open Propagator (StripProfile signedProfile)
open Moving.Stretch (data finiteKernel)
open PreparedYoung.Packet

variable {P : Moving} {G : Grid} {K ε Δ α B b B' b' Q d : ℝ} {φ χ : ℝ → ℝ} {m : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (O : Observation (domain ε) m H) (S : P.Stretch)
    (w : StripProfile α ε φ) (hm : 0 < m) (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (B₀ : C(P.Time,ℝ)) (hχ : GraphKernel.Window χ)
    (hK : 0 ≤ K) (hb : CutBound G Δ 0 m K P.base B b)
    (hb' : CutBound G Δ 0 (m+1) K P.base B' b')

include hb hb' in
theorem fundamental (hB : 0 ≤ B) (hB' : 0 ≤ B') (hΔ : 0 < Δ) (hd : 1 ≤ d)
    (ℓ prim : P.Paths G K (domain ε) m) :
    let D := data w hm hp
    let F := S.truncated w hm hp B₀ hχ d
    let H := S.full w hm hp B₀
    P.Y O (principal hK (F.act G K) (H.act G K) ℓ prim Δ) ≤
      P.yCost m * (((S.shiftCost m D.cost 1 * B' +
        B * log 2 * S.oneCost m (D.cutoffCost (1/2))) * ‖ℓ‖ +
          H.cost * B * ‖prim‖) * (d/Δ + d ^ (-(α-1)))) := by
  intro D F H
  have hd₀ := zero_lt_one.trans_le hd
  have h := principal_bound hK F H ℓ prim hb hb'
    (S.shiftCost_nonneg D.cost_nonneg hd₀.le m)
    (S.operator_shift D (Moving.shear w m B₀) hχ hd)
    (S.oneCost_nonneg (D.cutoffCost_nonneg (half_pos hd₀)) m)
    (S.operator_close D (Moving.shear w m B₀) hχ hd₀)
  have he : F.cost = H.cost := S.same_cost w hm hp B₀ hχ d
  rw [he, S.shiftCost_linear D d, S.tailCost_power D hd₀] at h
  refine (P.Y_upper O _).trans (mul_le_mul_of_nonneg_left (h.trans ?_) (P.yCost_pos m).le)

  have hf := Moving.Stretch.factor_comm hd hΔ (Real.rpow_nonneg hd₀.le (-(α-1)))
    (norm_nonneg prim) (S.shiftCost_nonneg D.cost_nonneg zero_le_one m)
    (S.oneCost_nonneg (D.cutoffCost_nonneg (by norm_num : (0:ℝ) < 1/2)) m)
    hB hB' (norm_nonneg ℓ) H.nonneg (le_refl 0)
  rw [Nat.cast_zero,zero_add] at hf
  rw [show D.α = α by rfl]
  refine le_trans ?_ hf
  exact le_of_eq (by ring)

theorem truncated_act (d : ℝ) (G : Grid) (K : ℝ) :
    (S.truncated w hm hp B₀ hχ d).act G K =
      (S.kernel (finiteKernel (data w hm hp) hχ d)).act G K -
        (Moving.vertical (Moving.shear w m B₀)).act G K :=
  minus_act (S.kernel (finiteKernel (data w hm hp) hχ d))
    (Moving.vertical (Moving.shear w m B₀)) G K

theorem cutoff_power (D : KernelData ε m) (hd : 0 < d) :
    D.cutoffCost (d/2) = D.cutoffCost (1/2) * d ^ (-(D.α-1)) := by
  rw [show d/2 = (1/2)*d by ring,show -(D.α-1) = 1 - D.α by ring]
  unfold KernelData.cutoffCost GraphKernel.tailMass
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hd.le]
  ring

theorem ratio_bound (T : P.Stretch) (hT : ∀ t, T.lam t = P.f)
    (hS : ∀ t : P.Time, P.f ≤ S.lam t) (t : P.Time) :
    ‖S.ratio T t‖ ≤ 1 := by
  change ‖((T.lam t / S.lam t : ℝ):ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_of_nonneg (div_nonneg (T.pos t).le (S.pos t).le),
    div_le_one (S.pos t),hT]
  exact hS t


theorem frozen_cost (I : LateGraph.Range) (hf : P.f ∈ Icc I.lo I.hi) :
    ((frozen P I hf).full w hm hp 0).cost ≤
      I.ceiling^m * ((data w hm hp).cost * 2^m * 8) * I.ceiling^m := by
  have h := (frozen P I hf).cost_bound w hm hp 0
  rw [norm_zero,zero_mul,mul_zero,add_zero] at h
  exact h

section Motion
open LateGraph.Motion

variable {L E : ℝ} (I : LateGraph.Range) (A : Motion L E) (b c : ℕ)
    (hf : A.f ∈ Icc I.lo I.hi) (hd : distance L ≤ I.lo)

include hf in
theorem motion_late_scale :
    inScale (A.stretch α b c) (A.clock α b c).J I.ceiling := by
  refine ⟨I.one_le_ceiling,fun t ht => ?_,fun t _ => I.ceiling_lower (hf.1.trans (A.lower t))⟩
  have h := (abs_le.mp (A.terminal_point (α := α) b c t ht).1).2
  change A.lam t ≤ _
  exact (show A.lam t ≤ A.f + distance L from by linarith).trans
    ((add_le_add hf.2 (distance_small L)).trans I.ceiling_upper)


theorem motion_frozen_scale :
    inScale (frozen (A.clock α b c) I hf) (A.clock α b c).I (A.stretch α b c).maxScale := by
  let t : (A.clock α b c).Time := ⟨0, right_mem_Icc.mpr A.negative.le⟩
  have he : (A.stretch α b c).lam t = A.f := A.law.final
  refine ⟨(A.stretch α b c).large,fun _ _ => ?_,fun _ _ => ?_⟩
  · exact he.symm.trans_le ((A.stretch α b c).upper t)
  · exact ((A.stretch α b c).lower t).trans_eq (congrArg (_ * ·) he)

include hd in
theorem motion_ratio (t : (A.clock α b c).Time) (ht : (t:ℝ) ∈ (A.clock α b c).J) :
    let S := A.stretch α b c
    let T := frozen (A.clock α b c) I hf
    T.lam t / S.lam t ∈ Icc (1/2:ℝ) 2 ∧
    |T.lam t - S.lam t| ≤ (I.lo⁻¹ * distance L) * S.lam t ∧
    ‖S.ratio T t - 1‖ ≤ I.lo⁻¹ * distance L := by
  intro S T
  have ha := (A.terminal_point (α := α) b c t ht).1
  have hb := A.lower t
  have hc := (A.law.pos t t.property).1
  have h : |T.lam t - S.lam t| ≤ (I.lo⁻¹ * distance L) * S.lam t := by
    change |A.f - A.lam t| ≤ I.lo⁻¹ * distance L * A.lam t
    rw [abs_sub_comm]
    refine ha.trans ?_
    have hh : 1 ≤ I.lo⁻¹ * A.lam t := by
      rw [inv_mul_eq_div,one_le_div I.pos]
      exact hf.1.trans hb
    exact (le_mul_of_one_le_right (distance_pos L).le hh).trans_eq (by ring)
  refine ⟨?_,h,S.ratio_norm T t h⟩
  change A.f / A.lam t ∈ _
  rw [mem_Icc,le_div_iff₀ hc,div_le_iff₀ hc]
  constructor <;> linarith only [hb,hf.1,hd,hc,(abs_le.mp ha).2]

end Motion
end GsqgSingular.LateStart
