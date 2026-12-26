/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldPhysical
public import GsqgSingular.PreparedOldTrialClass

@[expose] public section

/-!
# Preparation of the old field of a finite trial

This result quantifies over trial parameters after the threshold in l.
The estimate against the unprojected velocity is made exactly at the
times for which the geometric realization of the trial is known.
-/

noncomputable section
open Set Real Filter
open scoped ContDiff Topology
namespace GsqgSingular.PreparedOld
open SmoothStability FiniteHistory LayerScale GsqgSingular.Scales FrameChain MovingFrame
open TrialUpdate (Trials)
open TrialYoung Causal.Exterior StripTimes PacketBudget

variable {α C H lo : ℝ}

theorem trial_preparation (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H)
    (hC : 0 < C) (hlo : 0 < lo) (m : ℕ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ᶠ l : ℝ in atTop,
    ∀ {b first c K : ℝ}, 0 < first → 0 < c →
    ∀ (W : ℕ → Schauder.Window) (B : ℝ) (n i : ℕ)
      (y : Trials W α b first c K → Stage b), Family y →
    let F := fun v : Trials W α b first c K × Causal.Time (T b) =>
      outer ha hu B n i (radius α 20 l) v.1 (y v.1) v.2
    ∃ P : C(Trials W α b first c K × Causal.Time (T b), Input α C₀ l),
      (∀ v u, sqError (boxSize α l) (coord (P v) []) (coord (P u) []) ≤
        sqError (boxSize α l) (F v) (F u)) ∧
      (∀ v, OldField.Realized α (width α l) (radius α 20 l) (boxSize α l) (F v) →
        ∀ lam : ℝ, 0 < lam → lam ≤ exp ((2*H+1)*l) →
        ∀ j ≤ m, ∀ z : Point, |z.1| ≤ boxSize α l → |z.2| ≤ 2 →
          ‖iteratedFDeriv ℝ j (speed C H lam (P v)) z - iteratedFDeriv ℝ j (F v) z‖ ≤
            exp (-50000*mass C l)) ∧
      (∀ a : Trials W α b first c K, ∀ lam : Causal.Time (T b) → ℝ,
        (∀ t, lo/l^2 ≤ lam t) → (∀ t, lam t ≤ exp ((2*H+1)*l)) →
        let E := gradientPeak (degree C l) (cells H l) (cutoff α C C₀ l) lam
          (fun t => data (P (a,t)))
        Summable E ∧ (∑' n, E n) ≤ upperPower α C l ∧
          ∀ t n, ∀ z : ℂ, ‖z‖ ≤ 2 →
            |lam t*(grid H l).freq n| * ‖coeff C H (lam t) (P (a,t)) n z‖ +
              ‖deriv (coeff C H (lam t) (P (a,t)) n) z‖ ≤ E n) := by
  obtain ⟨C₀,hC₀,hclass⟩ := trial_class ha hu
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [field_close ha hu hH hC hC₀ m,field0 ha hu hH hC hC₀ hlo]
    with l hclose hsum b first c K hf hc W B n i y hy F
  obtain ⟨P,_,hlip,he⟩ := hclass hf hc (width_pos α l) (radius_pos α 20 l)
    (box_large ha l) W B n i y hy
  refine ⟨P,hlip,?_,?_⟩
  · intro v hv lam hp hmax
    exact hclose (P v) lam hp hmax (F v) (he v hv [])
  · intro a lam hmin hmax
    let _ : Nonempty (Causal.Time (T b)) := ⟨⟨0,le_rfl,(T_pos b).le⟩⟩
    exact hsum lam hmin hmax (fun t => P (a,t))

end GsqgSingular.PreparedOld
