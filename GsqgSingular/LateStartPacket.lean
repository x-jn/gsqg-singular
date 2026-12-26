/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartCancellation

@[expose] public section

/-!
# Decomposition at the differentiated finite primitive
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

variable {P : Moving} {G : Grid} {K Δ B b : ℝ} {m p : ℕ}
    {E : Set ℝ} [CompactSpace E] (hK : 0 ≤ K)
    (F H : P.Paths G K E m →L[ℂ] P.Paths G K E m)
    (S : P.Paths G K E m → P.Paths G K E m)
    (R : P.Paths G K E m → P.Paths G K E m → P.Paths G K E m)
    (Q E₀ E₁ : P.Paths G K E m → P.Paths G K E m)
    (f ℓ prim : P.Paths G K E m)
    (Z Pr bundle : ℕ → P.Paths G K E m)

def principal (Δ : ℝ) :=
  F (win (P.admissible hK) Δ ℓ + dx (P.admissible hK) Δ prim) - win (P.admissible hK) Δ (H ℓ)

def leading (Δ : ℝ) (p : ℕ) :=
  win (P.admissible hK) Δ ℓ + series (P.admissible hK) Δ p Z

def correction (Δ : ℝ) (p : ℕ) :=
  dx (P.admissible hK) Δ prim + derivativePart (P.admissible hK) Δ p Pr

def tail (Δ : ℝ) (p : ℕ) :=
  F (series (P.admissible hK) Δ p Z) + Q (localized (P.admissible hK) Δ p Z) -
    series (P.admissible hK) Δ p bundle

theorem initial_split (Δ : ℝ) (p : ℕ) :
    initial (P.admissible hK) Δ p ℓ prim Z Pr =
      leading hK ℓ Z Δ p + correction hK prim Pr Δ p := by
  unfold initial leading correction
  abel


theorem leading_sub (Δ : ℝ) (hp : 1 ≤ p) :
    leading hK ℓ Z Δ p - localized (P.admissible hK) Δ p Z =
      win (P.admissible hK) Δ (ℓ - Z 1) := by
  rw [leading, localized_eq hK Z Δ hp,add_sub_add_right_eq_sub]
  exact (map_sub _ _ _).symm

theorem packet_split (Δ : ℝ) (p : ℕ) :
    let a := P.admissible hK
    let v := initial a Δ p ℓ prim Z Pr
    let z := leading hK ℓ Z Δ p
    source F (nonlinear S R Q E₀ E₁ f) v (predicted a Δ p (H ℓ) bundle) =
      principal hK F H ℓ prim Δ + F (derivativePart a Δ p Pr) +
        tail hK F Q Z bundle Δ p +
        (Q v - Q z) + (Q z - Q (localized a Δ p Z)) + mixed Q f v +
        shear S R f v + (E₀ (f+v) - E₀ f) + E₁ (f+v) := by
  intro a v z
  simp only [source,nonlinear,predicted,principal,tail,v,initial,mixed,map_add]
  abel


theorem tail_cancel (p : ℕ) (Δ : ℝ) (β : C(P.Time,ℂ)) (Z' : ℕ → P.Paths G K E m)
    (W err u v : P.Paths G K E m)
    (h : F (series (P.admissible hK) Δ p Z) + Q (localized (P.admissible hK) Δ p Z) =
      W + series (P.admissible hK) Δ p (fun j => F (Z j)) + u)
    (h' : series (P.admissible hK) Δ p bundle =
      series (P.admissible hK) Δ p (fun j => mult β (Z' j)) +
        mult β v - mult β err) :
    tail hK F Q Z bundle Δ p = W +
      series (P.admissible hK) Δ p (fun j => F (Z j) - mult β (Z' j)) +
      (u - mult β v) + mult β err := by
  rw [tail,h,h',series_sub hK]
  abel

open scoped LateGraph.Moving

theorem derivative_size (hb : CutBound G Δ 0 m K P.base B b)
    (hB : 0 ≤ B) {A : ℝ} (ha : B * log 2 ≤ A) (p : ℕ) :
    ‖derivativePart (P.admissible hK) Δ p Pr‖ ≤
      B / Δ * (∑ j ∈ Finset.Icc 2 p, (j:ℝ)*A^(j-1)*‖Pr j‖) := by
  have h₀ : 0 ≤ B * log 2 := by positivity
  have hd : 0 ≤ B/Δ := (norm_nonneg _).trans
    ((P.admissible hK).mask_bounds hb E).2.1
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Complex.norm_natCast]
  have h := (norm_layer (P.admissible hK) hb hB (j-1) (Pr j)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ ha _) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left ((norm_dx (P.admissible hK) hb _).trans
    (mul_le_mul_of_nonneg_left h hd)) (Nat.cast_nonneg j)).trans_eq (by ring)

end GsqgSingular.LateStart
