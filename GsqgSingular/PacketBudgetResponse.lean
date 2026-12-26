/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetPrimitiveSub
public import GsqgSingular.LateIterationChoice
public import GsqgSingular.Horizontal.LatticeInput

@[expose] public section

/-!
# Exact response to a change of potential

The projected inverse uses one fixed solver for both inputs. The
primitive identity also covers the zero mode, where no division by
horizontal frequency is available.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Motion Moving observation)
open Propagator Hyperplane
open WeightedStep (projected projected_in projected_out labels)
open Band (density)
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

variable {L E α ε R Q K C : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
    {w : StripProfile α ε φ} {s : Band.Scales (α-1) R ε} {m b c : ℕ}
    {A : Motion L E} {G : Grid}
    {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)} {Y : ℝ → Graph (density φ)}
    {F : WeightedStep.Family ε m A.s} (p : A.Solver w s m b c C U Y F)
    (hm : 0 < m) (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (hK : 0 ≤ K)
    (N M : (A.clock α b c).Paths G K (domain ε) m)

private theorem projected_difference (G : Grid) (K : ℝ) {t : ℝ}
    (F : WeightedStep.Family ε m t) (h : ∀ k u v, F k (u-v) = F k u - F k v)
    (N M : ℤ → WeightedStep.Course ε m t) :
    projected G K F (N-M) = projected G K F N - projected G K F M := by
  funext j
  rw [Pi.sub_apply]
  by_cases hj : j ∈ labels G K
  · rw [projected_in _ _ _ _ hj,projected_in _ _ _ _ hj,projected_in _ _ _ _ hj,
      Pi.sub_apply,h]
  · rw [projected_out _ _ _ _ hj,projected_out _ _ _ _ hj,projected_out _ _ _ _ hj,
      sub_zero]

theorem selected_graph_sub :
    p.pickGraph hm hp hK (N-M) = p.pickGraph hm hp hK N - p.pickGraph hm hp hK M := by
  have hs (V W : (A.clock α b c).Paths G K (domain ε) m) :
      coeff (V-W) = coeff V - coeff W := by
    funext j
    rw [coeff_sub,Pi.sub_apply]
  have he : coeff (p.pickGraph hm hp hK (N-M)) =
      coeff (p.pickGraph hm hp hK N - p.pickGraph hm hp hK M) := by
    refine (p.pick_coeff hm hp hK (N-M)).trans ?_
    refine (congrArg (projected G K F) (hs N M)).trans ?_
    refine (projected_difference G K F p.difference (coeff N) (coeff M)).trans ?_
    exact (congrArg₂ (fun X Y : ℤ → WeightedStep.Course ε m A.s => X-Y)
      (p.pick_coeff hm hp hK N).symm (p.pick_coeff hm hp hK M).symm).trans
      (hs _ _).symm
  exact Capped.ext (fun j => congrFun he j)

theorem selected_velocity_sub :
    p.pickVelocity hm hp hK (N-M) = p.pickVelocity hm hp hK N - p.pickVelocity hm hp hK M := by
  unfold Motion.Solver.pickVelocity Motion.right Moving.Stretch.velocity
  rw [selected_graph_sub, map_sub, map_sub, sub_add_sub_comm, map_sub]

theorem selected_primitive_formula (j : ℤ) :
    coeff (p.pick hm hp hK N) j =
      (A.clock α b c).primitive (G.freq j) (coeff (p.pickGraph hm hp hK N) j)
        (coeff (p.pickVelocity hm hp hK N) j) :=
  (p.picked hm hp hK N).formula j

theorem selected_primitive_sub :
    p.pick hm hp hK (N-M) = p.pick hm hp hK N - p.pick hm hp hK M := by
  refine Capped.ext fun j => ?_
  rw [coeff_sub,selected_primitive_formula,selected_primitive_formula,
    selected_primitive_formula,selected_graph_sub,selected_velocity_sub,coeff_sub,coeff_sub,
    primitive_mode_sub]

theorem selected_change :
    let X := p.pickGraph hm hp hK (N+M) - p.pickGraph hm hp hK M
    let V := p.pick hm hp hK (N+M) - p.pick hm hp hK M
    let D := p.pickVelocity hm hp hK (N+M) - p.pickVelocity hm hp hK M
    A.Solution w hm hp b c (observation w s m) N V X (Motion.price φ α m C) ∧
      A.right w hm hp b c N X = D := by
  dsimp only
  rw [← selected_graph_sub,← selected_primitive_sub,← selected_velocity_sub,
    add_sub_cancel_right]
  exact ⟨p.picked hm hp hK N,rfl⟩

end GsqgSingular.PacketBudget
