/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartProduct
public import GsqgSingular.LateStartSizes

@[expose] public section

/-!
# Separation of background, replacement, and quadratic shear costs
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 950000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open Propagator (StripProfile)
open LateLipschitz (bilinear)

variable {P : Moving} {G : Grid} {K ε L a b x y r q α : ℝ} {φ : ℝ → ℝ} {m : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (O : Observation (domain ε) m H) (S : P.Stretch) (D : KernelData ε m)
    (w : StripProfile α ε φ) (hr : P.r₀ ≤ 1) (B : C(P.Time,ℝ))
    {f u v : P.Paths G K (domain ε) m}

theorem Y_both {E : Set ℝ} [CompactSpace E] (O : Observation E m H)
    (u : P.Paths G K E m) {C : ℝ}
    (hi : P.sliceMass P.I u ≤ C) (hj : P.sliceMass P.J u ≤ C) :
    P.Y O u ≤ P.yCost m * (C+C) :=
  (P.Y_upper O u).trans (mul_le_mul_of_nonneg_left
    ((P.workMass_compare u).1.trans (add_le_add hi hj)) (P.yCost_pos m).le)

theorem Y_split {E : Set ℝ} [CompactSpace E] (O : Observation E m H)
    (u : P.Paths G K E m) {A B : ℝ}
    (hi : P.sliceMass P.I u ≤ P.re * A) (hj : P.sliceMass P.J u ≤ P.r₀ * B) :
    P.Y O u ≤ outerCost m * B + P.D * (P.re * A) :=
  price_of_slices P O hi hj

theorem mixed_price (hs : ‖S.toPlain f‖ + ‖S.toPlain v‖ ≤ 1/16)
    (hv : ‖v‖ ≤ x) (hf : ‖S.toPlain f‖ ≤ y) :
    let c := (S.maxScale^m)^2 * quadCost D * x * y
    P.Y O (mixed (S.Q D) f v) ≤ P.yCost m * (c+c) := by
  intro c
  have hq := quadCost_nonneg D
  have hx := (norm_nonneg _).trans hv
  have hh (U : Set ℝ) (R : ℝ) (d : Window P U R) :
      P.sliceMass U (mixed (S.Q D) f v) ≤ c := by
    refine (d.slice_mixed S D S.large (fun t _ => S.upper t) (fun t _ => S.lower t) hs).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((P.sliceMass_le U v).trans hv)
      (by positivity)) hf (norm_nonneg _) (by positivity)
  exact Y_both O _ (hh _ _ (Window.early P)) (hh _ _ (Window.late P))


theorem cross_price (hv : ‖v‖ ≤ x) (hf : ‖S.toPlain f‖ ≤ y) (hB : ‖B‖ ≤ b) :
    let c := b * ((S.maxScale^m)^2 * productCost m * y * x)
    P.Y O (bilinear w hr B f v) ≤ P.yCost m * (c+c) := by
  intro c
  have hq := productCost_nonneg m
  have hy := (norm_nonneg _).trans hf
  have hb := (norm_nonneg _).trans hB
  have hh (U : Set ℝ) (R : ℝ) (d : Window P U R) :
      P.sliceMass U (bilinear w hr B f v) ≤ c := by
    have hβ (t : P.Time) (_ : (t:ℝ) ∈ U) : |B t| ≤ b := by
      rw [← Real.norm_eq_abs]
      exact (B.norm_coe_le_norm t).trans hB
    refine (d.cross S w hr B (always_inScale S U) hb hβ f v).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left hf (by positivity))
      ((P.sliceMass_le U v).trans hv) (slice_nonneg ..) (by positivity)) hb
  exact Y_both O _ (hh _ _ (Window.early P)) (hh _ _ (Window.late P))

theorem difference_slice {U : Set ℝ} {R : ℝ} (c : Window P U R)
    (hL : inScale S U L) (hs : ‖S.toPlain u‖ + ‖S.toPlain v‖ ≤ 1/16)
    (hu : P.sliceMass U u ≤ x) (hv : P.sliceMass U v ≤ x) (hd : P.sliceMass U (u-v) ≤ y) :
    P.sliceMass U (S.Q D u - S.Q D v) ≤
      R * ((L^m)^3 * quadCost D * (x+x) * y) := by
  have hp := c.pos
  have hl := zero_lt_one.trans_le hL.1
  have hq := quadCost_nonneg D
  have hx := (slice_nonneg ..).trans hu
  refine (c.slice_difference S D hL.1 hL.2.1 hL.2.2 hs).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hu hv)
    (by positivity)) hd (slice_nonneg ..) (by positivity)) hp.le


theorem derivative_price (hs : ‖S.toPlain u‖ + ‖S.toPlain v‖ ≤ 1/16)
    (hu : ‖u‖ ≤ x) (hv : ‖v‖ ≤ x) (hd : ‖u-v‖ ≤ y) :
    let c := (S.maxScale^m)^3 * quadCost D * (x+x) * y
    P.Y O (S.Q D u - S.Q D v) ≤ (outerCost m + P.D * P.re) * c := by
  intro c
  have hh (U : Set ℝ) (R : ℝ) (d : Window P U R) :
      P.sliceMass U (S.Q D u - S.Q D v) ≤ R * c :=
    difference_slice S D d (always_inScale S U) hs ((P.sliceMass_le U u).trans hu)
      ((P.sliceMass_le U v).trans hv) ((P.sliceMass_le U (u-v)).trans hd)
  exact (Y_split O _ (hh _ _ (Window.early P)) (hh _ _ (Window.late P))).trans_eq (by ring)

theorem replacement_price (hL : inScale S P.J L)
    (hs : ‖S.toPlain u‖ + ‖S.toPlain v‖ ≤ 1/16)
    (hu : P.sliceMass P.I u ≤ x) (hv : P.sliceMass P.I v ≤ x)
    (hu' : P.sliceMass P.J u ≤ y) (hv' : P.sliceMass P.J v ≤ y)
    (hd : P.sliceMass P.J (u-v) ≤ r) :
    P.Y O (S.Q D u - S.Q D v) ≤
      outerCost m * ((L^m)^3 * quadCost D * (y+y) * r) +
      P.D * (P.re * ((S.maxScale^m)^3 * quadCost D * (x+x) * (x+x))) :=
  Y_split O _
    (difference_slice S D (Window.early P) (always_inScale S P.I) hs hu hv
      (((Clip.early P).slice_sub u v).trans (add_le_add hu hv)))
    (difference_slice S D (Window.late P) hL hs hu' hv' hd)


theorem self_slice {U : Set ℝ} {R : ℝ} (c : Window P U R)
    (hL : inScale S U L) (hb : 0 ≤ b)
    (hB : ∀ t : P.Time, (t:ℝ) ∈ U → |B t| ≤ b)
    (hv : P.sliceMass U v ≤ x) :
    P.sliceMass U ((1/2:ℂ) • bilinear w hr B v v) ≤
      R * (b * ((L^m)^3 * productCost m * x^2)) := by
  have hp := c.pos
  have hl := zero_lt_one.trans_le hL.1
  have hq := productCost_nonneg m
  refine (c.toClip.slice_half _).trans ((c.self S w hr B hL hb hB v).trans ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (slice_nonneg ..) hv _) (by positivity))
    hb) hp.le

theorem self_price (hL : inScale S P.J L)
    (hB : ‖B‖ ≤ b) (ha : 0 ≤ a)
    (hB' : ∀ t : P.Time, (t:ℝ) ∈ P.J → |B t| ≤ a)
    (hv : P.sliceMass P.I v ≤ x) (hv' : P.sliceMass P.J v ≤ y) :
    P.Y O ((1/2:ℂ) • bilinear w hr B v v) ≤
      outerCost m * (a * ((L^m)^3 * productCost m * y^2)) +
        P.D * (P.re * (b * ((S.maxScale^m)^3 * productCost m * x^2))) := by
  refine Y_split O _
    (self_slice S w hr B (Window.early P) (always_inScale S P.I)
      ((norm_nonneg _).trans hB) ?_ hv)
    (self_slice S w hr B (Window.late P) hL ha hB' hv')
  intro t _
  rw [← Real.norm_eq_abs]
  exact (B.norm_coe_le_norm t).trans hB

end GsqgSingular.LateStart
