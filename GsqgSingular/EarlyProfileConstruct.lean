/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileConcrete

@[expose] public section

/-!
# The regularized early profile before the energy estimate

This is the characteristic construction in the proof of ep:tail.
It constructs the scalar itself together with the time derivatives
needed to start the backward estimate. No energy smallness is assumed.
-/

noncomputable section
open Set
open scoped ContDiff NNReal

namespace GsqgSingular.EarlyProfile
open EarlyKernel (kc)

variable {S α d ε R : ℝ} {χ b ν : ℝ → ℝ} {B Y : Velocity} {Wb : Path} {g : Field}
  {K N G H P : ℝ≥0} {m : ℕ}

/-- Choosing a larger Lipschitz bound makes no change to the assignment. -/
theorem Bounds.independent {ξ : ℝ → ℝ} {k : Point → Point} {D : Input}
    {K' N' J J' G' : ℝ≥0}
    (h : Bounds S K N J G ξ k D) (h' : Bounds S K' N' J' G' ξ k D)
    (hv : Spatial S (m+1) D.V) (hξ : ContDiff ℝ (m+1 : ℕ) ξ)
    (hg : ContDiff ℝ (m+1 : ℕ) D.g) :
    EqOn h.profile h'.profile (Icc 0 S) :=
  h'.profile_unique h.admissible (h.profile_spatial hv hξ hg)
    (h.profile_transport hv hξ hg) h.profile_terminal

def regularized (α d ε R : ℝ) (χ b ν : ℝ → ℝ) (B Y : Velocity) (Wb W : Path) : Velocity :=
  velocity (affine χ b + (B+Y)) ν (cutoff R) (kc α d ε) Wb W

def rightHandSide (v : Velocity) (W : Path) : Path :=
  fun s x => -(fderiv ℝ (W s) x (v s x))

theorem exists_profile (α : ℝ) (hS : 0 ≤ S) (hR : 1 ≤ R) (hε : 0 < ε) (hd : 0 < d)
    (hχ : ContinuousOn χ (Icc 0 S)) (hb : ContinuousOn b (Icc 0 S))
    (hH : ∀ t ∈ Icc 0 S, ‖χ t‖ ≤ (H : ℝ))
    (hP : ∀ t ∈ Icc 0 S, ‖b t‖ ≤ (P : ℝ))
    (hν : ContinuousOn ν (Icc 0 S)) (hN : ∀ t ∈ Icc 0 S, ‖ν t‖ ≤ (N : ℝ))
    (hB : Spatial S (m+1) B) (hY : Spatial S (m+1) Y)
    (hK : ∀ t ∈ Icc 0 S, ∀ x, ‖fderiv ℝ ((B+Y) t) x‖ ≤ (K : ℝ))
    (hodd : ∀ t ∈ Icc 0 S, ∀ x, (B+Y) t (-x) = -(B+Y) t x)
    (hy : ∀ t ∈ Icc 0 S, ∀ x, 2*R < |x.1| → Y t x = 0)
    (hw : Spatial S (m+1) Wb) (hwT : Transport S (affine χ b + B) Wb)
    (hw₀ : ∀ t ∈ Icc 0 S, ∀ x, Wb t x ∈ Icc 0 1)
    (hw₁ : ∀ t ∈ Icc 0 S, ∀ x, Wb t (-x) = Wb t x)
    (hw₂ : ∀ t ∈ Icc 0 S, ∀ x, 6/5 < |x.2| → Wb t x = 0)
    (hg : ContDiff ℝ (m+1 : ℕ) g) (hG : ∀ x, ‖fderiv ℝ g x‖ ≤ (G : ℝ))
    (hg₀ : ∀ x, g x ∈ Icc 0 1) (hg₁ : ∀ x, g (-x) = g x)
    (hg₂ : ∀ x, 6/5 < |x.2| → g x = 0)
    (hjoin : ∀ x, 2*R < |x.1| → g x = Wb S x) :
    ∃ W : Path,
      let v := regularized α d ε R χ b ν B Y Wb W
      let u := W-Wb
      let F := forcing Y ν (cutoff R) (kc α d ε) u
      Admissible S W ∧ W S = g ∧ (∀ t ∈ Icc 0 S, ∀ x, W t (-x) = W t x) ∧
      (∃ κ, Drift S κ v) ∧ Spatial S (m+1) v ∧ Spatial S (m+1) W ∧ Transport S v W ∧
      Spatial S m (rightHandSide v W) ∧ Difference S v F Wb u ∧ Spatial S (m+1) u ∧
      Spatial S m (source v F Wb u) ∧ CompactSlab S u := by
  have hwA : Admissible S Wb := ⟨(spatial_iff.mp hw).continuous,hw₀⟩
  have hs := hB.add hY
  have h := prepared_bounds (α := α) hS hR hε hd hχ hb hH hP hs hK hν hN hwA hg hG hg₀
  have hx : ContDiff ℝ (m+1 : ℕ) (cutoff R) := (cutoff_smooth R).of_le (by simp)
  have hv : Spatial S (m+1) (prepared χ b ν (B+Y) Wb g).V :=
    (affine_regular hχ hb (m+1)).add hs
  have hu := h.profile_spatial hv hx hg
  have hv' := h.spatial_velocity h.admissible hv hx
  refine ⟨h.profile,h.admissible,h.profile_terminal,prepared_even h hε hodd hw₁ hg₁,
    ⟨_, h.velocity_drift h.admissible⟩,hv',hu,h.profile_transport hv hx hg,hu.material hv'.lower,?_⟩
  refine h.regular_difference hv hx hg hwT hw ?_ hY.lower hjoin hg₂ hy
    (fun _ hr => cutoff_zero (zero_lt_one.trans_le hR) hr.le) hw₂
  intro t _ x
  exact (add_assoc _ _ _).symm

end GsqgSingular.EarlyProfile

