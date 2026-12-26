/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObserved
public import GsqgSingular.RecoveryEnergyBasic
public import GsqgSingular.Interaction
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

/-!
# Time regularity of the observation on physical prefixes

The full clocked path was only used as a continuous family. As soon as a
prefix is physical, its jets are jointly smooth there. The a.e. derivative
bound therefore holds at every point, including both one-sided endpoints.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.Causal.Observed
open Scales FiniteHistory
open TrialUpdate (Trials)

variable {α b c C first B S K : ℝ} {n : ℕ} {Ω : ℕ → Schauder.Window}
    {x : Trials Ω α b first c C} {ha : 1 < α} {hu : α < 2}

theorem strip_smooth (hp : FiniteHistory.physical ha hu n B x S) (hs : S ≤ T b) (i : ℕ) :
    UniformDecay.Regular S (strip ha hu.le B (T_pos b) n x i) := by
  have hq := TorusFlow.passive_regular (TorusFlow.of_solves hp.2) hp.2.velocitySmooth
    (Schauder.profile x i).regular
  have he := RecoveryEnergy.real_strip hp hs i
  refine ⟨hq.positive,hq.smooth.congr ?_,?_⟩
  · intro p hh
    exact congrFun (he hh.1) p.2
  · intro t ht
    rw [he ht]
    exact hq.periodic t ht

theorem matrix_smooth (hp : FiniteHistory.physical ha hu n B x S) (hs : S ≤ T b) (i : ℕ) :
    ContDiffOn ℝ ∞ (matrix ha hu.le B (T_pos b) n x i) (Icc 0 S) := by
  have hh (j : ℕ) :
      ContDiffOn ℝ ∞ (fun t => fderiv ℝ
        (Synthesis.velocity α (strip ha hu.le B (T_pos b) n x j t)) 0) (Icc 0 S) := by
    let v := fun t => Synthesis.velocity α (strip ha hu.le B (T_pos b) n x j t)
    have h := Interaction.velocity_smooth hu.le (strip_smooth hp hs j)
    have hd := ContDiffOn.fderiv_right (n := ∞) (f := v) isOpen_univ h
    exact hd.comp (f := fun t : ℝ => (t,(0:Point)))
      (contDiffOn_id.prodMk contDiffOn_const) (fun _ ht => ⟨ht,trivial⟩)
  have hm : ContDiffOn ℝ ∞ (fun t =>
      ∑ j ∈ Finset.range (i+1), Schauder.amplitude x j •
        fderiv ℝ (Synthesis.velocity α (strip ha hu.le B (T_pos b) n x j t)) 0) (Icc 0 S) :=
    ContDiffOn.sum (fun j _ => (hh j).const_smul (Schauder.amplitude x j))
  exact hm.congr fun _ ht => matrix_sum ha hu.le B (T_pos b) n x i ⟨ht.1,ht.2.trans hs⟩

theorem smooth_rate {M : ℝ → MovingFrame.Mat} (hS : 0 < S)
    (hc : ContDiffOn ℝ ∞ M (Icc 0 S)) (h : FirstStretch.Regular M (Icc 0 S) K) :
    ∀ t ∈ Icc 0 S, HasDerivWithinAt M (derivWithin M (Icc 0 S) t) (Icc 0 S) t ∧
      ‖derivWithin M (Icc 0 S) t‖ ≤ K := by
  let F := fun t => ‖derivWithin M (Icc 0 S) t‖
  have hd : ContinuousOn F (Icc 0 S) :=
    (hc.continuousOn_derivWithin (uniqueDiffOn_Icc hS) (by simp)).norm
  have he : (fun t => min (F t) K) =ᵐ[volume.restrict (Icc 0 S)] F := by
    filter_upwards [ae_restrict_of_ae h.2,ae_restrict_mem measurableSet_Icc] with t ht ht'
    apply min_eq_left
    unfold F
    rw [(ht ht').1.derivWithin (uniqueDiffOn_Icc hS _ ht')]
    exact (ht ht').2
  have hmink : Continuous (fun y : ℝ => min y K) := continuous_id.min continuous_const
  have hmin : ContinuousOn (fun t => min (F t) K) (Icc 0 S) := hmink.comp_continuousOn hd
  have hm := Measure.eqOn_Icc_of_ae_eq volume hS.ne he hmin hd
  intro t ht
  exact ⟨(hc.differentiableOn (by simp) t ht).hasDerivWithinAt,
    (hm ht).symm.le.trans (min_le_right _ _)⟩

theorem physical_rate (hp : FiniteHistory.physical ha hu n B x S) (hs : S ≤ T b) (i : ℕ)
    (hr : FirstStretch.Regular (matrix ha hu.le B (T_pos b) n x i) (Icc 0 S) (K * H b i ^ 2)) :
    let M := matrix ha hu.le B (T_pos b) n x i
    ∀ t ∈ Icc 0 S, HasDerivWithinAt M (derivWithin M (Icc 0 S) t) (Icc 0 S) t ∧
      ‖derivWithin M (Icc 0 S) t‖ ≤ K * H b i ^ 2 :=
  smooth_rate hp.2.positive (matrix_smooth hp hs i) hr

end GsqgSingular.Causal.Observed
