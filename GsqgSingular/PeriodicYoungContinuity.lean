/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PeriodicYoungLarge
public import GsqgSingular.TrialSource

@[expose] public section

/-!
# Continuity on the full lattice

The time-continuity estimate freezes one time slice at a time. Trial
continuity takes the time supremum inside the lattice sum.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology
namespace GsqgSingular.PeriodicYoung

variable {l δ T α ε : ℝ} {N : ℕ} {f g : Path}

theorem size_le (δ : ℝ) {w : Field} (hi : Integrable w) :
    size δ w ≤ ∫ x, |w x| := by
  simpa only [size,Real.norm_eq_abs] using setIntegral_le_integral
    (s := source δ) hi.norm (ae_of_all _ fun _ => norm_nonneg _)

def Small (m N : ℕ) (l T ε : ℝ) (F : Family) : Prop :=
  (∀ j, BddAbove (values T F j)) ∧ Summable (series m N l T F) ∧
  (∑' j, series m N l T F j) < ε

theorem small_of_l1 (hα : 1 < α) (hu : α < 2)
    (hl : 0 < l) (hn : 0 < N) (he : δ * N = l)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hT : 0 ≤ T) (m : ℕ) (hε : 0 < ε)
    (hi : ∀ t ∈ Icc 0 T, Integrable (f t))
    (hj : ∀ t ∈ Icc 0 T, Integrable (g t))
    (hb : ∀ t ∈ Icc 0 T, (∫ x, |f t x - g t x|) < ε / (2 * operatorBound α l δ m)) :
    Small m N l T ε (modes α δ f - modes α δ g) := by
  have ho := operatorBound_pos hα hu hl hδ m
  obtain ⟨h₁,h₂,h₃⟩ := modes_sub_le hα hu hl le_rfl hn he hδ hd hT m
    (B := ε / (2 * operatorBound α l δ m)) (by positivity)
    (fun t ht => (hi t ht).integrableOn) (fun t ht => (hj t ht).integrableOn)
    (fun t ht => (size_le δ ((hi t ht).sub (hj t ht))).trans (hb t ht).le)
  refine ⟨h₁,h₂,h₃.trans_lt ?_⟩
  rw [show operatorBound α l δ m * (ε / (2 * operatorBound α l δ m)) = ε/2 by
    field_simp]
  exact half_lt_self hε

def ContinuousModes {X : Type*} [TopologicalSpace X] (m N : ℕ) (l T : ℝ)
    (F : X → Family) : Prop :=
  (∀ z, ∀ t : Icc 0 T, ∀ ε : ℝ, 0 < ε → ∀ᶠ u : Icc 0 T in 𝓝 t,
    Small m N l 0 ε (fun _ => F z u - F z t)) ∧
  (∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ v in 𝓝 z, Small m N l T ε (F v - F z))

theorem continuousModes_of_uniformL1 {X : Type*} [TopologicalSpace X] {a : X → Path}
    (hα : 1 < α) (hu : α < 2) (hl : 0 < l) (hn : 0 < N) (he : δ * N = l)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hT : 0 ≤ T) (m : ℕ) (ha : TrialYoung.UniformL1 T a) :
    ContinuousModes m N l T (fun z => modes α δ (a z)) := by
  have ho := operatorBound_pos hα hu hl hδ m
  constructor
  · intro z t ε hε
    filter_upwards [ha.2.1 z t (ε / (2 * operatorBound α l δ m)) (by positivity)] with u h
    exact small_of_l1 (f := fun _ => a z u) (g := fun _ => a z t) hα hu hl hn he hδ hd
      le_rfl m hε (fun _ _ => ha.1 z u u.property)
      (fun _ _ => ha.1 z t t.property) (fun _ _ => h)
  · intro z ε hε
    filter_upwards [ha.2.2 z (ε / (2 * operatorBound α l δ m)) (by positivity)] with v h
    exact small_of_l1 hα hu hl hn he hδ hd hT m hε (ha.1 v) (ha.1 z) h

end GsqgSingular.PeriodicYoung
