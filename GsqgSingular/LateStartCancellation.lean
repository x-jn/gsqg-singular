/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartKernel
public import GsqgSingular.LateStartLayer

@[expose] public section

/-!
# Exact cancellation with the frozen polynomial, including its mean
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open PreparedYoung.Packet

variable {P : Moving} {G : Grid} {K ε Δ B b : ℝ} {m p : ℕ}
    (S T : P.Stretch) (D : KernelData ε m)
    (hK : 0 ≤ K) (hb : CutBound G Δ 0 m K P.base B b)
    (Z : ℕ → P.Paths G K (domain ε) m)
    (H V : P.Paths G K (domain ε) m →L[ℂ] P.Paths G K (domain ε) m)

include hb

theorem trailing_identity (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hv : ∀ n u, V ((P.admissible hK).shift G (domain ε) m n u) =
      (P.admissible hK).shift G (domain ε) m n (V u))
    (hs : Summable (extractedTerm S D hK Z Δ p))
    (hu : ∀ x, 8 * ‖S.toPlain (pureWave p (eta G Δ 0 x:ℂ) Z)‖ < 1)
    {W : P.Paths G K (domain ε) m}
    (hW : ∀ t x y,
      let O := observe G (ENNReal.ofReal K) P.W m t x y
      let z := (eta G Δ 0 x:ℂ)
      O (H (series (P.admissible hK) Δ p Z) + S.Q D (localized (P.admissible hK) Δ p Z)) -
        O (H (pureTail p z Z) + S.Q D (pureWave p z Z)) = O W) :
    (H - V) (series (P.admissible hK) Δ p Z) + S.Q D (localized (P.admissible hK) Δ p Z) =
      W + series (P.admissible hK) Δ p (fun j => (H - V) (Z j)) +
        extracted S D hK Z Δ p := by
  have hsub (z : P.Paths G K (domain ε) m) : (H-V) z = H z - V z := rfl
  simp only [hsub,series_sub hK]
  rw [series_intertwine hK hb V hv]
  apply observe_ext h₀ hε
  intro t x y
  have h := hW t x y
  simp only [map_add] at h
  simp only [map_sub,map_add,series_image hK hb H,observe_extracted S D hK Z hb hs t x y (hu x)]
  rw [← h]
  abel


theorem frozen_identity (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (β : C(P.Time,ℂ)) (F Q bundle : ℕ → P.Paths G K (domain ε) m)
    (err : P.Paths G K (domain ε) m)
    (he : ∀ j, bundle j = F j + Q j)
    (hs : Summable (extractedTerm T D.full hK Z Δ p))
    (hu : ∀ x, 8 * ‖T.toPlain (pureWave p (eta G Δ 0 x:ℂ) Z)‖ < 1)
    (hq : ∀ t x y,
      observe G (ENNReal.ofReal K) P.W m t x y (series (P.admissible hK) Δ p Q + err) =
      observe G (ENNReal.ofReal K) P.W m t x y
        (T.Q D.full (pureWave p (eta G Δ 0 x:ℂ) Z))) :
    series (P.admissible hK) Δ p (fun j => mult β (bundle j)) =
      series (P.admissible hK) Δ p (fun j => mult β (F j)) +
        mult β (extracted T D.full hK Z Δ p) - mult β err := by
  have hq' : series (P.admissible hK) Δ p Q + err = extracted T D.full hK Z Δ p := by
    refine observe_ext h₀ hε fun t x y => ?_
    rw [observe_extracted T D.full hK Z hb hs t x y (hu x)]
    exact hq t x y
  rw [← mult_series hK hb β p bundle,← mult_series hK hb β p F,← hq',
    show bundle = fun j => F j + Q j from funext he,series_add hK,map_add,map_add]
  abel

end GsqgSingular.LateStart
