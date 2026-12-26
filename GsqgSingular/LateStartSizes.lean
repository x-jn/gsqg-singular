/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartPacket

@[expose] public section

/-!
# Sizes of the initial packet and its two replacements
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open PreparedYoung.Packet

variable {P : Moving} {G : Grid} {K Δ B b A : ℝ} {m p : ℕ}
    {E : Set ℝ} [CompactSpace E] (hK : 0 ≤ K)
    (ℓ prim : P.Paths G K E m) (Z Pr : ℕ → P.Paths G K E m)
    {U : Set ℝ} (c : Clip P U)

def cutoffMass (p : ℕ) (A : ℝ) (Pr : ℕ → P.Paths G K E m) :=
  ∑ j ∈ Finset.Icc 2 p, (j:ℝ)*A^(j-1)*‖Pr j‖

def tailMass (U : Set ℝ) (p : ℕ) (A : ℝ) (Z : ℕ → P.Paths G K E m) :=
  ∑ j ∈ Finset.Icc 2 p, A^j * P.sliceMass U (Z j)

include c in
theorem Clip.slice_add (u v : P.Paths G K E m) :
    P.sliceMass U (u+v) ≤ P.sliceMass U u + P.sliceMass U v := by
  simp only [← c.exact_norm, Clip.apply, map_add]
  exact norm_add_le _ _

include c in
theorem Clip.slice_half (u : P.Paths G K E m) :
    P.sliceMass U ((1/2:ℂ) • u) ≤ P.sliceMass U u := by
  simp only [← c.exact_norm, Clip.apply, map_smul, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)

variable (hb : CutBound G Δ 0 m K P.base B b) (hB : 0 ≤ B) (ha : B * log 2 ≤ A)
include hb hB ha

theorem correction_size (p : ℕ) :
    ‖correction hK prim Pr Δ p‖ ≤ B/Δ * (‖prim‖ + cutoffMass p A Pr) := by
  rw [correction,mul_add]
  exact (norm_add_le ..).trans
    (add_le_add (norm_dx _ hb _) (derivative_size hK Pr hb hB ha p))


include c

theorem principal_size (v : P.Paths G K E m) :
    P.sliceMass U (win (P.admissible hK) Δ v) ≤ A * P.sliceMass U v := by
  have h := c.slice_layer hK hb hB 1 v
  rw [layer_succ,layer_zero,pow_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right ha (slice_nonneg ..))

theorem leading_size (p : ℕ) :
    P.sliceMass U (leading hK ℓ Z Δ p) ≤ A * P.sliceMass U ℓ + tailMass U p A Z :=
  (c.slice_add ..).trans (add_le_add (principal_size hK c hb hB ha ℓ)
    (series_bound hK c hb hB ha p Z))

theorem replacement_size (hp : 1 ≤ p) :
    P.sliceMass U (leading hK ℓ Z Δ p - localized (P.admissible hK) Δ p Z) ≤
      A * P.sliceMass U (ℓ-Z 1) := by
  rw [leading_sub hK ℓ Z Δ hp]
  exact principal_size hK c hb hB ha _

omit c in
theorem derivative_loss (p : ℕ) :
    P.sliceMass U (initial (P.admissible hK) Δ p ℓ prim Z Pr - leading hK ℓ Z Δ p) ≤
      B/Δ * (‖prim‖ + cutoffMass p A Pr) := by
  rw [initial_split hK, add_sub_cancel_left]
  exact (P.sliceMass_le ..).trans (correction_size hK prim Pr hb hB ha p)

theorem initial_size (p : ℕ) :
    P.sliceMass U (initial (P.admissible hK) Δ p ℓ prim Z Pr) ≤
      A * P.sliceMass U ℓ + tailMass U p A Z + B/Δ * (‖prim‖ + cutoffMass p A Pr) := by
  rw [initial_split hK]
  exact (c.slice_add ..).trans (add_le_add (leading_size hK ℓ Z c hb hB ha p)
    ((P.sliceMass_le ..).trans (correction_size hK prim Pr hb hB ha p)))


theorem linear_tail (p : ℕ) (F H : P.Paths G K E m →L[ℂ] P.Paths G K E m)
    (β : C(P.Time,ℂ)) {C : ℝ}
    (hf : ∀ u, P.sliceMass U (F u - mult β (H u)) ≤ C * P.sliceMass U u) :
    P.sliceMass U (series (P.admissible hK) Δ p (fun j => F (Z j) - mult β (H (Z j)))) ≤
      C * tailMass U p A Z := by
  have hA : 0 ≤ A := (by positivity : 0 ≤ B * log 2).trans ha
  refine (series_bound hK c hb hB ha p _).trans ?_
  rw [tailMass, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ =>
    (mul_le_mul_of_nonneg_left (hf (Z j)) (pow_nonneg hA _)).trans_eq (mul_left_comm ..)

end GsqgSingular.LateStart
