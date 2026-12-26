/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartPrice
public import GsqgSingular.LateIterationNorm

@[expose] public section

/-!
# Adding the fourteen contributions to the initial potential
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open PreparedYoung.Packet

variable {P : Moving} {G : Grid} {K Δ θ : ℝ} {m p : ℕ}
    {E : Set ℝ} [CompactSpace E] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (O : Observation E m V)

theorem sum_four {u v w y z : P.Paths G K E m}
    (he : u = v+w+y+z)
    (hv : P.Y O v ≤ θ) (hw : P.Y O w ≤ θ) (hy : P.Y O y ≤ θ) (hz : P.Y O z ≤ θ) :
    P.Y O u ≤ 4*θ := by
  rw [he]
  refine (P.Y_add ..).trans ((add_le_add ((P.Y_add ..).trans
    (add_le_add ((P.Y_add ..).trans (add_le_add hv hw)) hy)) hz).trans_eq ?_)
  ring

theorem price_add {u v : P.Paths G K E m} {x y : ℝ}
    (hu : P.Y O u ≤ x) (hv : P.Y O v ≤ y) :
    P.Y O (u+v) ≤ x+y := (P.Y_add O u v).trans (add_le_add hu hv)

theorem price_packet (hK : 0 ≤ K)
    (F H : P.Paths G K E m →L[ℂ] P.Paths G K E m)
    (S : P.Paths G K E m → P.Paths G K E m)
    (R : P.Paths G K E m → P.Paths G K E m → P.Paths G K E m)
    (Q E₀ E₁ : P.Paths G K E m → P.Paths G K E m)
    (f ℓ prim : P.Paths G K E m)
    (Z Pr bundle : ℕ → P.Paths G K E m) :
    let a := P.admissible hK
    let v := initial a Δ p ℓ prim Z Pr
    let z := leading hK ℓ Z Δ p
    P.Y O (principal hK F H ℓ prim Δ) ≤ θ →
    P.Y O (F (derivativePart a Δ p Pr)) ≤ θ →
    P.Y O (tail hK F Q Z bundle Δ p) ≤ 4*θ →
    P.Y O (Q v - Q z) ≤ θ →
    P.Y O (Q z - Q (localized a Δ p Z)) ≤ θ →
    P.Y O (mixed Q f v) ≤ θ →
    P.Y O (S v) ≤ θ →
    P.Y O (R f v) ≤ θ →
    P.Y O ((1/2 : ℂ) • R v v) ≤ θ →
    P.Y O (E₀ (f+v) - E₀ f) ≤ θ →
    P.Y O (E₁ (f+v)) ≤ θ →
    P.Y O (source F (nonlinear S R Q E₀ E₁ f) v (predicted a Δ p (H ℓ) bundle)) ≤ 14*θ := by
  intro a v z h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ hs
  have hi := price_add O (price_add O h₁ h₂) h₃
  have hj := price_add O (price_add O (price_add O hi h₄) h₅) h₆
  have hk := price_add O (price_add O h₇ h₈) h₉
  have h := price_add O (price_add O (price_add O hj hk) h₀) hs
  rw [packet_split]
  exact h.trans_eq (by ring)

end GsqgSingular.LateStart
