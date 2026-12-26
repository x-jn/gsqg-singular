/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldPaths

@[expose] public section

/-!
# Stability from observations in spatial L²

The exterior projection is made once per scale and acts even on
nonsmooth observations. At an admissible observation the preparation
approximates the given field itself. The continuity assertion does
not require derivatives of the observations to converge. Nor does it
identify two prepared fields driven by different clocks.
-/

noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology ContDiff
namespace GsqgSingular.PreparedOld
open Causal.Exterior StripTimes PacketBudget

variable {α C₀ D d R C H lo : ℝ}

theorem equal_observation {f g : Point → Point} {P Q : Class α D C₀ d R} (hr : 0 < R)
    (h : sqError R (coord P []) (coord Q []) ≤ sqError R f g) (he : EqOn f g (box R)) :
    P = Q := by
  have hz : sqError R f g = 0 := by
    have hp (z : box R) : PV.radius (f z - g z)^2 = 0 := by
      rw [he z.property,sub_self]
      simp [PV.radius,PV.sqLen]
    simp only [sqError,hp,integral_zero]
  rw [sqError_eq (coord_smooth hr P []).continuousOn (coord_smooth hr Q []).continuousOn,
    realize_coord hr,realize_coord hr,hz] at h
  have hs := (sq_nonpos_iff _).mp h
  exact inclusion_injective hr (sub_eq_zero.mp (norm_eq_zero.mp hs))

theorem all_observations (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H)
    (hC : 0 < C) (hC₀ : 1 ≤ C₀) (hlo : 0 < lo) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop,
    let R := boxSize α l
    let d := radius α 20 l
    let D := width α l
    ∃ J : C(Hilbert R,Input α C₀ l),
      LipschitzWith 1 (Causal.Exterior.inclusion ∘ J) ∧
      (∀ P, J (Causal.Exterior.inclusion P) = P) ∧
      (∀ f P, ‖f - Causal.Exterior.inclusion (J f)‖ ≤ ‖f - Causal.Exterior.inclusion (P : Input α C₀ l)‖) ∧
      (∀ f P, ‖f - Causal.Exterior.inclusion (P : Input α C₀ l)‖ ≤ ‖f - Causal.Exterior.inclusion (J f)‖ → J f = P) ∧
      (∀ f : Point → Point, ∀ hf : Admissible α D C₀ d R f,
        ∀ lam : ℝ, 0 < lam → lam ≤ exp ((2*H+1)*l) →
        ∀ n ≤ m, ∀ z : Point, |z.1| ≤ R → |z.2| ≤ 2 →
          ‖iteratedFDeriv ℝ n (speed C H lam (J (realize hf.smooth.continuousOn))) z -
            iteratedFDeriv ℝ n f z‖ ≤ exp (-50000 * mass C l)) ∧
      (∀ {U V : Type} [TopologicalSpace U] [TopologicalSpace V] [CompactSpace V] [Nonempty V]
        (F : U → V → Hilbert R) (L : U → V → ℝ),
        Continuous (Function.uncurry F) → Continuous (Function.uncurry L) →
        (∀ x y, L x y ∈ Icc (lo/l^2) (exp ((2*H+1)*l))) →
        Paths C H m (fun x y => J (F x y)) L) := by
  filter_upwards [paths ha hu hH hC hC₀ hlo m,field_close ha hu hH hC hC₀ m]
    with l hp he R d D
  have hr : 0 < R := box_pos _ _
  obtain ⟨J,h₁,h₂,h₃,h₄⟩ := project_box α (width_pos α l) (radius_pos α 20 l)
    hr (zero_le_one.trans hC₀)
  refine ⟨J,h₁,h₂,h₃,h₄,?_,?_⟩
  · intro f hf lam hl hb
    rw [realize_bundle hr hf,h₂]
    exact he _ lam hl hb f (bundle_coord hr hf [])
  · intro U V hu hv hv' hv₀ F L hF hL hmin
    exact hp _ L (J.continuous.comp hF) hL hmin

end GsqgSingular.PreparedOld
