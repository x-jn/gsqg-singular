/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartSizes
public import GsqgSingular.LateGraphCommutator
public import GsqgSingular.LateGraphSlice
public import GsqgSingular.LateGraphShear

@[expose] public section

/-!
# Linear replacement and the cutoff derivative at the fundamental mode
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open PreparedYoung.Packet

variable {P : Moving} {G : Grid} {K Δ B b B' b' A C D M : ℝ} {m p : ℕ}
    {E : Set ℝ} [CompactSpace E] (hK : 0 ≤ K)
    (F H T : P.Diagonal E m) (β : C(P.Time,ℂ))
    (ℓ prim : P.Paths G K E m) (Z Pr : ℕ → P.Paths G K E m)

theorem principal_bound (hb : CutBound G Δ 0 m K P.base B b)
    (hb' : CutBound G Δ 0 (m+1) K P.base B' b')
    (hC : 0 ≤ C) (h : F.ShiftBound C) (hD : 0 ≤ D) (hd : F.Close H D) :
    ‖principal hK (F.act G K) (H.act G K) ℓ prim Δ‖ ≤
      C * (B'/Δ) * ‖ℓ‖ + B * log 2 * (D * ‖ℓ‖) + F.cost * (B/Δ * ‖prim‖) := by
  have he := F.error_bound H hK hC h hD hd hb hb' prim ℓ
  rw [Nat.cast_zero,zero_add] at he
  exact he

theorem vertical_shift (a : C(P.Time,Jet E m)) (n : ℤ) (u : P.Paths G K E m) :
    (Moving.vertical a).act G K ((P.admissible hK).shift G E m n u) =
      (P.admissible hK).shift G E m n ((Moving.vertical a).act G K u) := by
  refine Capped.ext fun j => ?_
  rw [Moving.Diagonal.coefficient,Admissible.shift_coeff,Admissible.shift_coeff,
    Moving.Diagonal.coefficient]
  rfl

theorem minus_act (F H : P.Diagonal E m) (G : Grid) (K : ℝ) :
    (F.minus H).act G K = F.act G K - H.act G K :=
  ContinuousLinearMap.ext fun u => F.minus_act H u


theorem linear_early (hM : 0 ≤ M) (hβ : ∀ t : P.Time, (t:ℝ) ∈ P.I → ‖β t‖ ≤ M)
    (u : P.Paths G K E m) :
    P.sliceMass P.I (F.act G K u - mult β (T.act G K u)) ≤
      (F.cost + M*T.cost) * P.sliceMass P.I u := by
  have h := (Clip.early P).slice_clock β hM hβ (T.act G K u)
  have ht := h.trans (mul_le_mul_of_nonneg_left (T.slice_bound P.I u) hM)
  exact ((Clip.early P).slice_sub ..).trans
    ((add_le_add (F.slice_bound P.I u) ht).trans_eq (by ring))

theorem linear_late (hC : 0 ≤ C) (h : F.Close H C)
    (hc : ∀ u : P.Paths G K E m, P.sliceMass P.J (H.act G K u - mult β (T.act G K u)) ≤
      D * P.sliceMass P.J u) (u : P.Paths G K E m) :
    P.sliceMass P.J (F.act G K u - mult β (T.act G K u)) ≤
      (C+D) * P.sliceMass P.J u := by
  rw [show F.act G K u - mult β (T.act G K u) = (F.act G K u - H.act G K u) +
    (H.act G K u - mult β (T.act G K u)) by abel]
  exact ((Clip.late P).slice_add ..).trans
    ((add_le_add (F.close_slice P.J H hC h u) (hc u)).trans_eq (add_mul ..).symm)


variable {ε α : ℝ} {φ : ℝ → ℝ}
    (w : Propagator.StripProfile α ε φ) (B₀ B₁ : C(P.Time,ℝ))

theorem linear_shear (u : P.Paths G K (domain ε) m) :
    ‖(Moving.vertical (Moving.shear w m (B₀-B₁))).act G K u‖ ≤
      ((2^(m+1)-1) * (‖B₀-B₁‖ * ‖w.heightJet m‖)) * ‖u‖ := by
  refine ((Moving.vertical _).norm_apply u).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Moving.shear_norm w m (B₀-B₁)) (sub_nonneg.mpr
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))) (norm_nonneg _)

end GsqgSingular.LateStart
