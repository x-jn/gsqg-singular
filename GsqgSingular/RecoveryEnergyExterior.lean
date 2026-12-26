/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyInput
public import GsqgSingular.TrialField

@[expose] public section

/-!
# The actual trial exterior in the physical comparison equation

The raw field before scaling is identified with the velocity used by
the trial. Its short younger part and the distinguished profile give
the exact material derivative for the global glued profile.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

open GlobalEnergy

variable {α b c C first B S t : ℝ} {n i j : ℕ} {Ω : ℕ → Window}
  {z : Trials Ω α b first c C} {y : ℕ → Stage b} {hα : 1 < α} {hu : α < 2}

theorem younger_regular (hα : 1 < α) (hu : α ≤ 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (j : ℕ) (ht : t ∈ Icc 0 (T b)) :
    SmoothPeriodic (TrialYoung.younger hα hu B n z j t) := by
  rw [TrialYoung.younger_eq_sum]
  exact sum_reg (fun _ _ => TrialYoung.layer_regular hα hu B n z ⟨t,ht⟩ _)

theorem physical_split (hp : physical hα hu n B z S) (hS : S ≤ T b) (hi : i+1 ≤ n)
    (ht : t ∈ Icc 0 S) :
    active α (Schauder.amplitude z (i+1))
      (Causal.Observed.speed hα hu.le B (T_pos b) n z i t +
        Synthesis.velocity α (TrialYoung.younger hα hu.le B n z (i+1) t))
      (strip hα hu.le B (T_pos b) n z (i+1) t) =
        Clock.physicalVelocity hα hu.le B (datum n z) t := by
  let A := fun k => TorusFlow.passive (TorusFlow.of_solves hp.2) (labels n (i+1) z k) t
  let F := TrialYoung.layer hα hu.le B n z t
  have h := active_split (I := Finset.range (i+1+1)) (F := labels n (i+1) z)
    (z := 0) hu.le hp.2 (Schauder.profile z (i+1)).regular
    (fun k _ => labels_regular n (i+1) z k) (labels_sum hi z) ht
  have he : (∑ k ∈ Finset.range (i+1), A k) =
      ∑ k ∈ Finset.range (i+1), F k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    exact older_passive hp hS (Finset.mem_range.mp hk) ht
  have ht' := Icc_subset_Icc_right hS ht
  have hF (k : ℕ) (_ : k ∈ Finset.range (i+1)) : SmoothPeriodic (F k) :=
    TrialYoung.layer_regular hα hu.le B n z ⟨t,ht'⟩ _
  have hY := younger_regular hα hu.le B n z (i+1) ht'
  have hsum : (∑ k ∈ Finset.range (i+1+1), A k) =
      (∑ k ∈ Finset.range (i+1), F k) + TrialYoung.younger hα hu.le B n z (i+1) t := by
    rw [Finset.sum_range_succ,he]
    exact congrArg ((∑ k ∈ Finset.range (i+1), F k) + ·) (younger_passive hp hS (i+1) ht)
  dsimp only at h
  rw [hsum,velocity_sum_two hu.le (sum_reg hF) hY,velocity_sum hu.le hF] at h
  rw [TrialYoung.speed_sum hα hu.le B n z ⟨t,ht'⟩ i,real_strip hp hS (i+1) ht]
  exact h

def outerVelocity (hα : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (i : ℕ) : Velocity := fun t =>
  Causal.Observed.speed hα hu.le B (T_pos b) n z i t +
    PV.Convolution.exteriorVelocity α (lengthAt α first y i t) (turn y (i+1) t)
      (TrialYoung.younger hα hu.le B n z i t)

theorem scaled_outer (hα : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (y : ℕ → Stage b) (i : ℕ) (t : ℝ) :
    OldField.scaled (span y first t (i+1)) (TrialUpdate.axis y (i+1) t) ((y i).M t)
      (outerVelocity hα hu B n z y i t) =
    TrialYoung.outer hα hu B n i
      (Real.exp (α/100 * √(L b i)) ^ (1-(α-1)/20)) z (y i) t := rfl

theorem trial_material_velocity (hp : physical hα hu n B z S) (hS : S ≤ T b)
    (hi : i+1 ≤ n) (ht : t ∈ Icc 0 S) (hf : 0 < first) (y : ℕ → Stage b) (G : Field) :
    let K := PV.Convolution.squareVelocity α (lengthAt α first y i t) (turn y (i+1) t)
    let a := Schauder.amplitude z (i+1)
    Clock.physicalVelocity hα hu.le B (datum n z) t -
      a • K (strip hα hu.le B (T_pos b) n z (i+1) t) + a • K G =
    outerVelocity hα hu B n z y i t + a • K G +
      K (TrialYoung.younger hα hu.le B n z (i+1) t) := by
  intro K a
  have ht' := Icc_subset_Icc_right hS ht
  have hδ : 0 < span y first t (i+1) :=
    width_pos hf (fun j _ => (y j).F.positive t ht')
  have he := axis_unit y (i+1) ht'
  have hL : 0 < lengthAt α first y i t := cutLength_pos hδ _ _ _
  have heq := Cut.glue_velocity hα hu hL (transpose_radius he)
    (strip_regular hα hu.le B (T_pos b) n z (i+1) ht')
    (younger_regular hα hu.le B n z (i+1) ht') a
    (Causal.Observed.speed hα hu.le B (T_pos b) n z i t) G
  rw [square_replacement (physical_split hp hS hi ht)] at heq
  unfold outerVelocity
  rw [TrialYoung.younger_succ hα hu.le B n z t hi]
  exact heq

def Division.gluedEquation (P : Division) (hα : 1 < α) (hu : α < 2)
    (B : ℝ) (n : ℕ) (z : Trials Ω α b first c C) (y : ℕ → Stage b) (i : ℕ) : Prop :=
  ∀ l < P.N+1, ∀ t ∈ Ioo 0 (P.ℓ l), ∀ x,
    let s := t+P.τ l
    let K := PV.Convolution.squareVelocity α (lengthAt α first y i s) (turn y (i+1) s)
    UniformDecay.time (P.ℓ l) (P.G l) t x + fderiv ℝ (P.G l t) x
      ((outerVelocity hα hu B n z y i s + Schauder.amplitude z (i+1) • K (P.G l t) +
        K (TrialYoung.younger hα hu.le B n z (i+1) s)) x) = P.r l t x

theorem Division.gluedEquation.equation {P : Division} (h : P.gluedEquation hα hu B n z y i)
    (hp : physical hα hu n B z S) (hS : S ≤ T b) (hf : 0 < first)
    (hi : i+1 ≤ n) (htime : Divided P.N S P.τ P.ℓ) :
    P.equation hα hu B n z y i := by
  intro l hl t ht x
  have hshift := htime.mem hl (Ioo_subset_Icc_self ht)
  exact (congrArg (fun v : VectorField => UniformDecay.time (P.ℓ l) (P.G l) t x +
    fderiv ℝ (P.G l t) x (v x)) (trial_material_velocity hp hS hi hshift hf y (P.G l t))).trans
      (h l hl t ht x)

end GsqgSingular.RecoveryEnergy
