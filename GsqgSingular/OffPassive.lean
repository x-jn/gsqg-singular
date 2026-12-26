/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffSplit
public import GsqgSingular.RecoveryEnergyBasic

@[expose] public section

/-! # Passive transport of every fixed prefix -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.OffCenter

open MeasureTheory Metric SmoothLimit SmoothStability
open Scales LayerScale FrameChain TrialUpdate
open FiniteHistory (datum strip caps physical)
open StripLimit (Expansion InitialJets)
open scoped ContDiff ENNReal Topology
variable {α b first c C c' C' S r t : ℝ} {W : ℕ → Schauder.Window}
  {q : StripLimit.Profile} {g : LayerScale.Rows} {a : StripLimit.Amplitude}
  {θ : ℕ → Path} {u : ℕ → Velocity}
  {f : ℕ → Smooth} {i j k n m : ℕ}

set_option maxHeartbeats 2000000
set_option maxRecDepth 7500

def Carried (S : ℝ) (V : Velocity) (G : Path) : Prop :=
  UniformDecay.Regular S G ∧
    ∀ t ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun s => G s x)
      (-(fderiv ℝ (G t) x (V t x))) (Icc 0 S) t

theorem carried_passive {V : Velocity} {G : Path} {F : Field}
    (h : TorusFlow.Regular S V) (hv : ContDiffOn ℝ ∞ V.uncurry (Icc 0 S ×ˢ (univ : Set Point)))
    (hf : SmoothPeriodic F) (he : EqOn G (TorusFlow.passive h F) (Icc 0 S)) :
    Carried S V G := by
  have hr := TorusFlow.passive_regular h hv hf
  refine ⟨⟨hr.positive,hr.smooth.congr ?_,?_⟩,?_⟩
  · exact fun z hz => congrFun (he hz.1) z.2
  · intro t ht
    rw [he ht]
    exact hr.periodic t ht
  intro t ht x
  rw [he ht]
  exact (TorusFlow.passive_transport h hv hf ht x).congr
    (fun s hs => congrFun (he hs) x) (congrFun (he ht) x)

variable {z : ℕ → Trials W α b first c C}

theorem Recovered.carried (h : Recovered z q u g) (a : StripLimit.Amplitude) (i n : ℕ) :
    Carried (T b) (u n) (front a q i n) := by
  obtain ⟨ha,hu,B,Y,_,_,_,_,rfl,rfl,hp,_⟩ := h
  let V := TorusFlow.of_solves (hp n).2
  let F := ∑ j ∈ Finset.range (i+1), a n j • (Schauder.profile (z n) j).val
  have hf : SmoothPeriodic F := GlobalEnergy.sum_reg (fun j _ =>
    GlobalEnergy.smul_reg (Schauder.profile (z n) j).regular (a n j))
  refine carried_passive V (hp n).2.velocitySmooth hf ?_
  intro t ht
  funext x
  change (∑ j ∈ Finset.range (i+1), a n j * strip ha hu.le (B n) (T_pos b) n (z n) j t x) =
    F (TorusFlow.back V t x)
  simp only [F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [RecoveryEnergy.real_strip (hp n) le_rfl j ht]
  rfl

end GsqgSingular.OffCenter
