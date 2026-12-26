/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileActive
public import GsqgSingular.EarlyProfileContinuity

@[expose] public section

/-!
# The physical family at fixed scales

The slow strip enters the continuity argument with one spatial
derivative for the principal value. The terminal trace and exterior
fields require only local joint continuity with the parameters.
-/

noncomputable section
open Set
open scoped NNReal ContDiff

namespace GsqgSingular.EarlyProfile
open EarlyKernel (Kd kc εc εc_pos Kd_jets)

variable {α d R M S : ℝ} {K N G H L J A : ℝ≥0} {m : ℕ}

def earlyInput (α d : ℝ) (χ b ν : ℝ → ℝ) (Wb : Path) (O Y : Velocity) (g : Field) :
    Input := prepared χ b ν (background α d ν Wb O + Y) Wb g

theorem early_bounds {χ b ν : ℝ → ℝ} {Wb : Path} {O Y : Velocity} {g : Field}
    (ha : 1 < α) (hb : α < 2) (hd : 0 < d) (hS : 0 ≤ S) (hR : 1 ≤ R)
    (hχ : ContinuousOn χ (Icc 0 S)) (hc : ContinuousOn b (Icc 0 S))
    (hH : ∀ t ∈ Icc 0 S, ‖χ t‖ ≤ (H : ℝ)) (hL : ∀ t ∈ Icc 0 S, ‖b t‖ ≤ (L : ℝ))
    (hν : ContinuousOn ν (Icc 0 S)) (hN : ∀ t ∈ Icc 0 S, ‖ν t‖ ≤ (N : ℝ))
    (ho : Spatial S (m+1) O) (hK : slopeBound S O K)
    (hY : Spatial S (m+1) Y) (hJ : slopeBound S Y J)
    (hw : Spatial S (m+1+1) Wb)
    (hwT : Transport S (affine χ b + background α d ν Wb O) Wb)
    (h₁ : ∀ t ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (Wb t) x‖ ≤ (A : ℝ))
    (h₂ : ∀ t ∈ Icc 0 S, ∀ x, ‖iteratedFDeriv ℝ 2 (Wb t) x‖ ≤ (A : ℝ))
    (hw₀ : ∀ x, Wb 0 x ∈ Icc 0 1)
    (hg : ContDiff ℝ (m+1 : ℕ) g) (hG : ∀ x, ‖fderiv ℝ g x‖ ≤ (G : ℝ))
    (hg₀ : ∀ x, g x ∈ Icc 0 1) :
    Bounds S (2*H + L + (N * responseConstant ha A + K + J)) N cutoffConstant G
      (cutoff R) (kc α d (εc α M)) (earlyInput α d χ b ν Wb O Y g) := by
  have hB := background_spatial ha hb hd hν hw ho
  have hhat := background_slope ha hb hd hν hN hw h₁ h₂ ho hK
  have hW := hwT.admissible_initial hw (hhat.affine_drift hB hχ hc hH hL) hw₀
  exact prepared_bounds hS hR (εc_pos α M) hd hχ hc hH hL (hB.add hY)
    (hhat.add hJ hB hY) hν hN hW hg hG hg₀

variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
  {τ : P → ℝ} {W Wb : P → Path} {χ b ν : P → ℝ → ℝ} {O Y : P → Velocity} {g : P → Field}
  {T : ℝ≥0}

theorem early_assignment (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (hτ : Continuous τ) (hT : ∀ p, τ p ≤ (T : ℝ))
    (hχ : Continuous (fun z : P × Icc (0:ℝ) 1 => χ z.1 (τ z.1 * z.2)))
    (hc : Continuous (fun z : P × Icc (0:ℝ) 1 => b z.1 (τ z.1 * z.2)))
    (hν : Continuous (fun z : P × Icc (0:ℝ) 1 => ν z.1 (τ z.1 * z.2)))
    (ho : Continuous (fun z : (P × Icc (0:ℝ) 1) × Point =>
      O z.1.1 (τ z.1.1 * z.1.2) z.2))
    (hy : Continuous (fun z : (P × Icc (0:ℝ) 1) × Point =>
      Y z.1.1 (τ z.1.1 * z.1.2) z.2))
    (hw : CJets 1 (fun z : P × Icc (0:ℝ) 1 => Wb z.1 (τ z.1 * z.2)))
    (hg : Continuous (fun z : P × Point => g z.1 z.2))
    (h : ∀ p, Bounds (τ p) K N J G (cutoff R) (kc α d (εc α M))
      (earlyInput α d (χ p) (b p) (ν p) (Wb p) (O p) (Y p) (g p)))
    (had : ∀ p, Admissible (τ p) (W p))
    (hs : ∀ p, Spatial (τ p) (m+1) (W p))
    (ht : ∀ p, Transport (τ p)
      (driftEarly α d M R (χ p) (b p) (ν p) (Wb p) (O p) (Y p) (W p)) (W p))
    (hS : ∀ p, W p (τ p) = g p) : LocallyUniform τ W := by
  have hK := (Kd_jets (n := 0) ha hb hd hw).continuous
  have hB : Continuous (fun z : (P × Icc (0:ℝ) 1) × Point =>
      (background α d (ν z.1.1) (Wb z.1.1) (O z.1.1) + Y z.1.1)
        (τ z.1.1 * z.1.2) z.2) :=
    (((hν.comp continuous_fst).smul hK).add ho).add hy
  have hp := prepared_family hτ hχ hc hν
    (B := fun p => background α d (ν p) (Wb p) (O p) + Y p) hB
    (Wb := Wb) hw.continuous hg
  exact locallyUniform_of_continuous (Family.solutions_normalized h hT hp had hs ht hS)

end GsqgSingular.EarlyProfile
