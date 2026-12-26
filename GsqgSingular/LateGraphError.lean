/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphVelocity
public import GsqgSingular.LateGraphCommutator

@[expose] public section

/-!
# Localized linear error with its two geometric gains

Both powers of the geometric scales are explicit. The constant in
front depends on the clock estimates, the kernel and the cutoff
moments at two fixed orders. It is independent of the cell count.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 820000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateGraph.Moving.Stretch
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open Propagator (StripProfile signedProfile)

variable {P : Moving} {ε α Q K C R T V B₀ B₁ c c' Δ d : ℝ}
  {m i n : ℕ} {φ χ : ℝ → ℝ} {G : Grid}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (S : Stretch P) (D : KernelData ε m)

theorem shiftCost_linear (d : ℝ) :
    S.shiftCost m D.cost d = S.shiftCost m D.cost 1 * d := by
  unfold shiftCost
  ring

theorem tailCost_power (hd : 0 < d) :
    S.oneCost m (D.cutoffCost (d/2)) =
      S.oneCost m (D.cutoffCost (1/2)) * d ^ (-(D.α-1)) := by
  rw [show d/2 = (1/2)*d by ring,show -(D.α-1) = 1 - D.α by ring]
  unfold oneCost KernelData.cutoffCost GraphKernel.tailMass
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hd.le]
  ring

def commCost (B₀ B₁ a C L : ℝ) (n : ℕ) :=
  P.yCost m * ((S.shiftCost m D.cost 1 * B₁ +
     B₀ * Real.log ((n:ℝ)+2) * S.oneCost m (D.cutoffCost (1/2))) * (P.jetCost m * C) +
       a * B₀ * L)

theorem primitiveCost_nonneg (hR : 0 ≤ R) (hT : 0 ≤ T) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (m : ℕ) : 0 ≤ P.primitiveCost m C R T V := by
  have hi : 0 ≤ P.initialCost R m := by unfold initialCost; positivity
  exact add_nonneg (mul_nonneg hi (P.tracePrice_nonneg hT zero_le_one hC))
    (mul_nonneg (sq_nonneg _) hV)

theorem factor_comm {x y a b r s u v : ℝ}
    (hd : 1 ≤ d) (hΔ : 0 < Δ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hi : i ≤ n) :
    (x*d * (b/Δ) + a*Real.log ((i:ℝ)+2) * (y*u)) * r + s * (a/Δ) * v ≤
      ((x*b + a*Real.log ((n:ℝ)+2)*y) * r + s*a*v) * (d/Δ + u) := by
  have h₁ : 0 < (i:ℝ)+2 := by positivity
  have h₂ : 0 ≤ Real.log ((i:ℝ)+2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have h₃ := Real.log_le_log h₁ (add_le_add (Nat.cast_le.mpr hi) (le_refl 2))
  have h₄ := zero_le_one.trans hd
  have h₅ : 1/Δ ≤ d/Δ+u :=
    (div_le_div_of_nonneg_right hd hΔ.le).trans (le_add_of_nonneg_right hu)
  have h₆ := div_nonneg h₄ hΔ.le
  calc
    _ = (x*b * (d/Δ) + a*Real.log ((i:ℝ)+2)*y*u) * r + s*a*v*(1/Δ) := by ring
    _ ≤ (x*b * (d/Δ + u) + a*Real.log ((n:ℝ)+2)*y*(d/Δ + u)) * r +
        s*a*v*(d/Δ + u) := by
      have := h₂.trans h₃
      gcongr
      all_goals linarith only [hu,h₆]
    _ = _ := by ring

theorem operator_error (b : Path P ε m) (hχ : GraphKernel.Window χ)
    (O : Observation (domain ε) m H) {N U X Y : P.Paths G K (domain ε) m}
    (hu : P.Inverse O N U X Y C R T V) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hK : 0 ≤ K) (hΔ : 0 < Δ) (hd : 1 ≤ d) (hi : i ≤ n)
    (hb : CutBound G Δ i m K P.base B₀ c) (hb' : CutBound G Δ i (m+1) K P.base B₁ c')
    (hB : 0 ≤ B₀) (hB' : 0 ≤ B₁) :
    P.Y O ((S.operator (finiteKernel D hχ d) b).localError (S.operator D.full b) hK Δ i U X) ≤
      S.commCost D B₀ B₁ (S.operator D.full b).cost C (P.primitiveCost m C R T V) n *
      (d/Δ + d ^ (-(D.α-1))) * P.Y O N := by
  have hd₀ := zero_lt_one.trans_le hd
  have h := (S.operator (finiteKernel D hχ d) b).error_Y (S.operator D.full b) hK O
    (S.shiftCost_nonneg D.cost_nonneg hd₀.le m) (S.operator_shift D b hχ hd)
    (S.oneCost_nonneg (D.cutoffCost_nonneg (half_pos hd₀)) m)
    (S.operator_close D b hχ hd₀) hb hb' hu hΔ hB hB'
  have ha := S.operator_same_cost D b hχ d
  rw [ha,S.shiftCost_linear D d,S.tailCost_power D hd₀] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (P.Y_nonneg O N))
  unfold commCost
  rw [mul_assoc (P.yCost m) _ (d/Δ + _)]
  exact mul_le_mul_of_nonneg_left (factor_comm hd hΔ (Real.rpow_nonneg hd₀.le _)
    (primitiveCost_nonneg hu.initial.lift_nonneg hu.initial.tiny_nonneg hC hV m)
    (S.shiftCost_nonneg D.cost_nonneg zero_le_one m)
    (S.oneCost_nonneg (D.cutoffCost_nonneg (by norm_num : (0:ℝ)<1/2)) m)
    hB hB' (mul_nonneg (P.jetCost_pos _).le hC) (S.operator D.full b).nonneg hi)
      (P.yCost_pos _).le

theorem velocityCost_nonneg (A : Diagonal P (domain ε) m) (hC : 0 ≤ C) :
    0 ≤ S.velocityCost A C :=
  mul_nonneg S.nonneg (add_nonneg
    (mul_nonneg A.nonneg (mul_nonneg (P.jetCost_pos m).le hC)) (P.workCost_pos m).le)

theorem pk_comm (w : StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (B : C(P.Time,ℝ))
    (hχ : GraphKernel.Window χ) (O : Observation (domain ε) m H)
    {N U X : P.Paths G K (domain ε) m}
    (hu : P.Inverse O N U X (S.velocity (S.full w hm hp B) N X)
      C R T (S.velocityCost (S.full w hm hp B) C)) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hΔ : 0 < Δ) (hd : 1 ≤ d) (hi : i ≤ n)
    (hb : CutBound G Δ i m K P.base B₀ c) (hb' : CutBound G Δ i (m+1) K P.base B₁ c')
    (hB : 0 ≤ B₀) (hB' : 0 ≤ B₁) :
    P.Y O ((S.truncated w hm hp B hχ d).act G K (localDx hK Δ i U X) -
      (P.admissible hK).mask G (domain ε) m (etaCoeff G Δ i) ((S.full w hm hp B).act G K X)) ≤
      S.commCost (data w hm hp) B₀ B₁ (S.full w hm hp B).cost C
        (P.primitiveCost m C R T (S.velocityCost (S.full w hm hp B) C)) n *
        (d/Δ + d ^ (-(α-1))) * P.Y O N :=
  S.operator_error (data w hm hp) (shear w m B) hχ O hu hC
    (S.velocityCost_nonneg _ hC) hK hΔ hd hi hb hb' hB hB'

end GsqgSingular.LateGraph.Moving.Stretch
