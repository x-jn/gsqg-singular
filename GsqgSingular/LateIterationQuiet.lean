/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungStrong
public import GsqgSingular.PreparedYoungControl
public import GsqgSingular.PreparedOldLateDefs
public import GsqgSingular.PreparedYoungParity
public import GsqgSingular.YoungStripLateTrackedTrial
public import GsqgSingular.LateLipschitzTangent

@[expose] public section

/-!
# The zero background and the two zero exterior increments

These are admissible inputs to the nonlinear iteration. The principal
harmonic, the carrier and the resulting nonlinear response are retained.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration.Example
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open StripTimes
open PreparedYoung.Packet (parity_zero tracked_zero)
open scoped LateGraph.Moving

variable {G : Grid} {K α ε M J l : ℝ} {E : Set ℝ} [CompactSpace E]
  {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {I : Type*} [TopologicalSpace I]

theorem quiet_strong (P : Moving) (S : P.Stretch) (G : Grid) (K ε l : ℝ) (m : ℕ) :
    PreparedYoung.Strong P S (m+1 : ℝ) (fun _ => epsilon l ^ 3)
      (0 : P.Paths G K (domain ε) m) := by
  refine ⟨fun _ _ => 0,fun _ => 0,summable_zero,fun _ => le_rfl,?_,?_,?_⟩
  · rw [tsum_zero]
    positivity
  · intro i t
    have hz : Capped.coeff (0 : P.Paths G K (domain ε) m) i = 0 := map_zero (atIndex ..)
    rw [hz,map_zero]
    rfl
  · intro i t
    have hz : GraphKernel.high (S.lam t) (G.freq i) (0 : Jet (domain ε) (m+1)) = 0 := by
      refine le_antisymm ((PreparedYoung.high_polynomial (S.pos t).le _ _).trans ?_)
        (GraphKernel.high_nonneg (S.pos t).le _ _)
      simp
    simp only [hz,mul_zero,zero_mul,le_refl]

theorem quiet_young (P : Moving) (O : Observation E m F)
    (α l : ℝ) (hL : 0 < nextScale l) (x : P.Paths G K E m) :
    PreparedYoung.Controlled P α l m (1/32) O (fun _ => 0) x := by
  have h : P.Y O (0 : P.Paths G K E m) ≤ (1/32) * nextScale l ^ (-2*PacketBudget.ballPower α m) := by
    rw [LateLipschitz.zero_Y]
    positivity
  refine ⟨h,fun {_} _ => h,?_⟩
  intro u v _ _
  simpa only [sub_self,LateLipschitz.zero_Y] using
    mul_nonneg (show (0:ℝ) ≤ 1/32 / nextScale l by positivity) ((P.Z O).mass_nonneg (u-v))

theorem quiet_old (P : Moving) (ε M J l : ℝ) (m : ℕ) :
    PreparedOld.Late.Control P ε M J l m (fun _ => 0) := by
  refine ⟨fun _ _ _ => parity_zero _,0,le_rfl,sq_nonneg _,?_,?_,?_⟩
  · rw [mul_zero]
    exact sq_nonneg _
  · rw [mul_zero,zero_mul]
    exact sq_nonneg _
  · intro u v _ _
    simp

theorem quiet_old_tracked (Q : I → Moving) (S : Set ℝ) [CompactSpace S]
    (ε M J l : ℝ) (m : ℕ) :
    PreparedOld.Late.ContinuousFamily S Q ε M J l m (fun _ _ => 0) :=
  fun _ _ _ => tracked_zero

theorem quiet_preserves (Q : I → Moving) (ε M J l : ℝ) (m : ℕ) :
    YoungStrip.Late.Preserves Q ε M J l m (fun _ _ => 0) :=
  ⟨fun _ _ _ _ => parity_zero _,fun _ _ _ _ _ _ => tracked_zero⟩

end GsqgSingular.LateIteration.Example
