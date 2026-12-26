/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateLipschitzProduct
public import GsqgSingular.LateGraphShear

@[expose] public section

/-!
# Difference of the physical shear terms

All products use the capped path space. The scalar factor 1/2 is
retained in the potential identity. It may be discarded when taking
an upper bound.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateLipschitz
open scoped LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph Propagator

variable {P : Moving} {G : Grid} {K ε α : ℝ} {m : ℕ}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {φ : ℝ → ℝ} {F : P.Time → ℝ} {C D a b e : ℝ}

def linearPrice (P : Moving) (m : ℕ) (A e : ℝ) :=
  P.yCost m * ((2^(m+1)-1) * (e*A)) * P.jetCost m

theorem linear_difference (O : Observation (domain ε) m H)
    (w : StripProfile α ε φ) (B Bhat : C(P.Time,ℝ)) (he : ‖B-Bhat‖ ≤ e)
    (x u v : P.Paths G K (domain ε) m) :
    let S := (Moving.vertical (Moving.shear w m (B-Bhat))).act G K
    P.Y O (S (x+u) - S (x+v)) ≤
      linearPrice P m ‖w.heightJet m‖ e * (P.Z O).mass (u-v) := by
  intro S
  let A := Moving.vertical (Moving.shear w m (B-Bhat))
  have hc : A.cost ≤ (2^(m+1)-1) * (e * ‖w.heightJet m‖) := by
    exact mul_le_mul_of_nonneg_left ((Moving.shear_norm w m _).trans
      (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
      (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  rw [← map_sub,add_sub_add_left_eq_sub]
  refine (P.Y_upper O _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((A.norm_apply (u-v)).trans (mul_le_mul hc
    (P.Z_compare O (u-v)).2 (norm_nonneg _) (A.nonneg.trans hc))) (P.yCost_pos _).le).trans_eq ?_
  unfold linearPrice
  ring

theorem shear_identity (w : StripProfile α ε φ) (hr : P.r₀ ≤ 1)
    (B Bhat : C(P.Time,ℝ)) (f x u v : P.Paths G K (domain ε) m) :
    let S := (Moving.vertical (Moving.shear w m (B-Bhat))).act G K
    let R := bilinear w hr Bhat (G := G) (K := K) (m := m)
    LateStart.shear S R f (x+u) - LateStart.shear S R f (x+v) =
      (S (x+u) - S (x+v)) + R f (u-v) +
      (1/2:ℂ) • R (x+u) (u-v) + (1/2:ℂ) • R (u-v) (x+v) := by
  intro S R
  have h : u - v = (x+u) - (x+v) := by abel
  rw [h]
  unfold LateStart.shear R
  rw [bilinear_sub_left,bilinear_sub_right,bilinear_sub_right,smul_sub,smul_sub]
  abel

def shearPrice (P : Moving) (m : ℕ) (A e C D a b : ℝ) :=
  linearPrice P m A e + productPrice P m a b * C +
    productPrice P m a b * (D+1) + productPrice P m a b * (D+1)

theorem shear_difference (O : Observation (domain ε) m H)
    (w : StripProfile α ε φ) (hr : P.r₀ ≤ 1)
    (B Bhat : C(P.Time,ℝ)) (he : ‖B-Bhat‖ ≤ e)
    {f x u v : P.Paths G K (domain ε) m}
    (hf : Sized P F C f) (hx : Sized P F D x)
    (hu : (P.Z O).mass u ≤ 1) (hv : (P.Z O).mass v ≤ 1)
    (hF : ∀ t : P.Time, P.w m t ≤ F t)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : ∀ t : P.Time, (t:ℝ) ∈ P.I → ‖Bhat t‖ * F t * P.w m t ≤ a * P.allowance t)
    (hj : ∀ t : P.Time, (t:ℝ) ∈ P.J → ‖Bhat t‖ * F t * P.w m t ≤ P.r₀ * b * P.allowance t) :
    let S := (Moving.vertical (Moving.shear w m (B-Bhat))).act G K
    let R := bilinear w hr Bhat (G := G) (K := K) (m := m)
    P.Y O (LateStart.shear S R f (x+u) - LateStart.shear S R f (x+v)) ≤
      shearPrice P m ‖w.heightJet m‖ e C D a b * (P.Z O).mass (u-v) := by
  intro S R
  have hF₀ (t : P.Time) := (P.w_pos m t).le.trans (hF t)
  have hw (t : P.Time) := (P.w_pos m t).le
  have h₁ := hx.add ((sized_Z P O u).mono hF hu)
  have h₂ := hx.add ((sized_Z P O v).mono hF hv)
  have h := sized_Z P O (u-v)
  have hc : ‖(1/2:ℂ)‖ ≤ 1 := by norm_num
  have h₃ := pair_price O w hr Bhat (show ‖(1:ℂ)‖ ≤ 1 by simp) hf h hF₀ hw ha hb hi hj
  rw [one_smul] at h₃
  have h₄ := pair_price O w hr Bhat hc h₁ h hF₀ hw ha hb hi hj
  have h₅ := pair_price O w hr Bhat hc h h₂ hw hF₀ ha hb
    (fun t ht => (mul_right_comm ..).trans_le (hi t ht))
    (fun t ht => (mul_right_comm ..).trans_le (hj t ht))
  have h₆ := linear_difference O w B Bhat he x u v
  rw [shear_identity]
  refine ((P.Y_add O _ _).trans (add_le_add ((P.Y_add O _ _).trans
    (add_le_add ((P.Y_add O _ _).trans (add_le_add h₆ h₃)) h₄)) h₅)).trans_eq ?_
  unfold shearPrice
  ring

end GsqgSingular.LateLipschitz
