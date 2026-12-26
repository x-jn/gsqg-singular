/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldTrial
public import GsqgSingular.TrialWidthsOld
public import GsqgSingular.ScalesUniform

@[expose] public section

/-!
# Comparison with the old velocity at the actual stage of a finite trial

The projection is constructed on the entire parameter space. Its
identification with the true old velocity is local in time, requiring
the plateau and the observed matrix only at the instant of comparison.
The growth and amplitude hypotheses are those of the width estimate.
-/

noncomputable section
open Set Real Filter
open scoped ContDiff Topology
namespace GsqgSingular.PreparedOld
open GsqgSingular.Scales FrameChain FiniteHistory TrialYoung
open TrialUpdate (Trials axis)
open PacketBudget Causal.Exterior

variable {α C c Cₘ lo : ℝ}

theorem box_eq (α b : ℝ) (i : ℕ) :
    boxSize α (L b i) = StripTimes.width α (L b i) * Q b (i+1)^1000 := by
  rw [boxSize,q_scales,show (1000:ℝ) = ((1000:ℕ):ℝ) by norm_num,Real.rpow_natCast]

theorem realized (ha : 1 < α) (hu : α < 2) (hc : 0 < c)
    (hC : 0 ≤ C) (hCₘ : 0 < Cₘ) (hlo : 0 < lo) (C' P₀ : ℝ) (m : ℕ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ᶠ b : ℝ in atTop,
    ∀ first : ℝ, 0 < first → L b 0 ^ (-P₀) ≤ first ^ α →
    ∀ (W : ℕ → Schauder.Window) (B : ℝ) (n i : ℕ), i ≤ n →
    ∀ (y : ℕ → Trials W α b first c C → Stage b), Family (y i) →
    let l := L b i
    let F := fun v : Trials W α b first c C × Causal.Time (T b) =>
      outer ha hu B n i (radius α 20 l) v.1 (y i v.1) v.2
    ∃ P : C(Trials W α b first c C × Causal.Time (T b), Input α C₀ l),
      (∀ v u, sqError (boxSize α l) (coord (P v) []) (coord (P u) []) ≤
        sqError (boxSize α l) (F v) (F u)) ∧
      ∀ z : Trials W α b first c C,
      let p := fun j => y j z
      let g := lengths p
      let δ := LayerScale.width b first g
      ∀ {c' : ℝ}, LayerScale.Growth b c' C' n g →
      (∀ j ≤ n, Schauder.amplitude z j = LayerScale.amplitude α b first g j) →
      ∀ t : Icc 0 (T b),
      (∀ j ≤ i, ∀ x ∈ OldField.rectangle (axis p j t) (δ j t / 2) (δ j t / 2),
        strip ha hu.le B (T_pos b) n z j t x = 1) →
      (p i).M t = Causal.Observed.matrix ha hu.le B (T_pos b) n z i t →
      ∀ lam : ℝ, 0 < lam → lam ≤ exp ((2*C+1)*l) →
      ∀ j ≤ m, ∀ x : Point, |x.1| ≤ boxSize α l → |x.2| ≤ 2 →
        ‖iteratedFDeriv ℝ j (speed Cₘ C lam (P (z,t))) x -
          iteratedFDeriv ℝ j (F (z,t)) x‖ ≤ exp (-50000*mass Cₘ l) := by
  obtain ⟨C₀,hC₀,hs⟩ := trial_preparation ha hu hC hCₘ hlo m
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [eventually_all_L hs, TrialWidths.eventually_realized ha hu hc C C' P₀]
    with b htrial hreal first hf hp W B n i hi y hy l F
  obtain ⟨P,hlip,hclose,_⟩ := htrial i hf hc W B n i (y i) hy
  refine ⟨P,hlip,?_⟩
  intro z p g δ c' hg he t hpl hM
  have h : OldField.Realized α (StripTimes.width α l) (radius α 20 l)
      (boxSize α l) (F (z,t)) := by
    rw [show boxSize α l = _ from box_eq α b i]
    exact hreal first hf hp W z B n p hg he i hi t hpl hM
  exact hclose (z,t) h

end GsqgSingular.PreparedOld
