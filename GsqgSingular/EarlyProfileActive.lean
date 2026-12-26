/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileBackground

@[expose] public section

/-!
# Characteristic solution for the physical early equation

The inputs O and Y are the old and young exterior fields multiplied
by the vertical cutoff. The self-interaction of Wb is computed by the
principal value Kd. Only the unknown difference is regularized.
-/

noncomputable section
open Set
open scoped NNReal ContDiff

namespace GsqgSingular.EarlyProfile
open EarlyKernel (kc εc εc_pos)

variable {S α d R : ℝ} {χ b ν : ℝ → ℝ} {O Y : Velocity} {Wb : Path} {g : Field}
  {K N G H P J A : ℝ≥0} {m : ℕ}

def driftEarly (α d M R : ℝ) (χ b ν : ℝ → ℝ) (Wb : Path) (O Y : Velocity)
    (W : Path) : Velocity :=
  regularized α d (εc α M) R χ b ν (background α d ν Wb O) Y Wb W

/-- Existence with the true slow-strip equation, a finite number of
prescribed derivatives and the actual inner and outer cutoffs. The
subsequent smallness estimates concern this same profile. -/
theorem early_transport (ha : 1 < α) (hb : α < 2) (hS : 0 ≤ S)
    (hR : 1 ≤ R) (hd : 0 < d) (M : ℝ)
    (hχ : ContinuousOn χ (Icc 0 S)) (hc : ContinuousOn b (Icc 0 S))
    (hH : ∀ t ∈ Icc 0 S, ‖χ t‖ ≤ (H : ℝ)) (hP : ∀ t ∈ Icc 0 S, ‖b t‖ ≤ (P : ℝ))
    (hν : ContinuousOn ν (Icc 0 S)) (hN : ∀ t ∈ Icc 0 S, ‖ν t‖ ≤ (N : ℝ))
    (ho : Spatial S (m+1) O) (hK : slopeBound S O K)
    (hY : Spatial S (m+1) Y) (hJ : slopeBound S Y J)
    (ho' : ∀ t ∈ Icc 0 S, ∀ x, O t (-x) = -O t x)
    (hY' : ∀ t ∈ Icc 0 S, ∀ x, Y t (-x) = -Y t x)
    (hy : ∀ t ∈ Icc 0 S, ∀ x, 2*R < |x.1| → Y t x = 0)
    (hw : Spatial S (m+1+1) Wb)
    (hwT : Transport S (affine χ b + background α d ν Wb O) Wb)
    (h₁ : ∀ t ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (Wb t) x‖ ≤ (A : ℝ))
    (h₂ : ∀ t ∈ Icc 0 S, ∀ x, ‖iteratedFDeriv ℝ 2 (Wb t) x‖ ≤ (A : ℝ))
    (hw₀ : ∀ x, Wb 0 x ∈ Icc 0 1)
    (hw₁ : ∀ t ∈ Icc 0 S, ∀ x, Wb t (-x) = Wb t x)
    (hw₂ : ∀ t ∈ Icc 0 S, ∀ x, 114/100 ≤ |x.2| → Wb t x = 0)
    (hg : ContDiff ℝ (m+1 : ℕ) g) (hG : ∀ x, ‖fderiv ℝ g x‖ ≤ (G : ℝ))
    (hg₀ : ∀ x, g x ∈ Icc 0 1) (hg₁ : ∀ x, g (-x) = g x)
    (hg₂ : ∀ x, 114/100 ≤ |x.2| → g x = 0)
    (hjoin : ∀ x, 2*R < |x.1| → g x = Wb S x) :
    ∃ W : Path,
      let v := driftEarly α d M R χ b ν Wb O Y W
      let u := W-Wb
      let F := forcing Y ν (cutoff R) (kc α d (εc α M)) u
      Admissible S W ∧ W S = g ∧ (∀ t ∈ Icc 0 S, ∀ x, W t (-x) = W t x) ∧
      (∃ κ, Drift S κ v) ∧ Spatial S (m+1) v ∧ Spatial S (m+1) W ∧ Transport S v W ∧
      Spatial S m (rightHandSide v W) ∧ Difference S v F Wb u ∧ Spatial S (m+1) u ∧
      Spatial S m (source v F Wb u) ∧ CompactSlab S u := by
  have hB := background_spatial ha hb hd hν hw ho
  have hL := background_slope ha hb hd hν hN hw h₁ h₂ ho hK
  have hW := hwT.admissible_initial hw (hL.affine_drift hB hχ hc hH hP) hw₀
  have hp : ∀ t ∈ Icc 0 S, ∀ x, (background α d ν Wb O+Y) t (-x) =
      -(background α d ν Wb O+Y) t x := by
    intro t ht x
    simp only [Pi.add_apply, background_odd ha hb hd ν hw₁ ho' t ht, hY' t ht, neg_add]
  exact exists_profile α hS hR (εc_pos α M) hd hχ hc hH hP hν hN hB hY
    (hL.add hJ hB hY) hp hy hw.lower hwT hW.range hw₁
    (fun t ht x hx => hw₂ t ht x (by linarith)) hg hG hg₀ hg₁
    (fun x hx => hg₂ x (by linarith)) hjoin

end GsqgSingular.EarlyProfile

