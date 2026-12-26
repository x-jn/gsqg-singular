/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileAssignment

@[expose] public section

/-!
# One early assignment for all available derivative orders

Select the transport solution using only a first spatial derivative.
Any higher orders available at the same scale hold for that solution,
including the corresponding spatial derivatives of its time derivative
and of the source in the difference equation.
-/

noncomputable section
open Set
open scoped NNReal ContDiff

namespace GsqgSingular.EarlyProfile
open EarlyKernel (kc εc)

variable {α d R M S : ℝ} {K N G J : ℝ≥0} {m n : ℕ}
  {χ b ν : ℝ → ℝ} {W Wb : Path} {O Y : Velocity} {g : Field}
  {ξ : ℝ → ℝ} {k : Point → Point} {D : Input}

/-- Transfer spatial derivatives using equality on the physical interval. -/
theorem Spatial.congr_interval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → Point → E} (hf : Spatial S m f) (he : EqOn f g (Icc 0 S)) :
    Spatial S m g := by
  have h : (fun t : Icc 0 S => f t) = fun t : Icc 0 S => g t :=
    funext fun t => he t.property
  rw [spatial_iff, ← h]
  exact spatial_iff.mp hf

theorem Bounds.upgrade (h : Bounds S K N J G ξ k D)
    (ha : Admissible S W) (hs : Spatial S (n+1) W)
    (ht : Transport S (velocity D.V D.ν ξ k D.Wb W) W) (hS : W S = D.g)
    (hv : Spatial S (m+1) D.V) (hξ : ContDiff ℝ (m+1 : ℕ) ξ)
    (hg : ContDiff ℝ (m+1 : ℕ) D.g) :
    Spatial S (m+1) W :=
  (h.profile_spatial hv hξ hg).congr_interval (h.profile_unique ha hs ht hS).symm

theorem early_upgrade (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    (h : Bounds S K N J G (cutoff R) (kc α d (εc α M))
      (earlyInput α d χ b ν Wb O Y g))
    (had : Admissible S W) (hs : Spatial S (n+1) W)
    (ht : Transport S (driftEarly α d M R χ b ν Wb O Y W) W) (hS : W S = g)
    (hχ : ContinuousOn χ (Icc 0 S)) (hc : ContinuousOn b (Icc 0 S))
    (ho : Spatial S (m+1) O) (hy : Spatial S (m+1) Y)
    (hw : Spatial S (m+1+1) Wb) (hg : ContDiff ℝ (m+1 : ℕ) g) :
    let v := driftEarly α d M R χ b ν Wb O Y W
    let u := W-Wb
    let F := forcing Y ν (cutoff R) (kc α d (εc α M)) u
    Spatial S (m+1) v ∧ Spatial S (m+1) W ∧ Spatial S m (rightHandSide v W) ∧
      Spatial S (m+1) u ∧ Spatial S (m+1) F ∧ Spatial S m (source v F Wb u) := by
  have hν : ContinuousOn ν (Icc 0 S) := h.amp
  have hV : Spatial S (m+1) (earlyInput α d χ b ν Wb O Y g).V :=
    (affine_regular hχ hc (m+1)).add ((background_spatial ha hb hd hν hw ho).add hy)
  have hx : ContDiff ℝ (m+1 : ℕ) (cutoff R) := (cutoff_smooth R).of_le (by simp)
  have hW := h.upgrade had hs ht hS hV hx hg
  have hv := h.spatial_velocity had hV hx
  have hu := hW.sub hw.lower
  have hF := h.spatial_forcing had hy hx
  exact ⟨hv,hW,hW.material hv.lower,hu,hF,hu.source hv.lower hw.lower hF.lower⟩

end GsqgSingular.EarlyProfile
