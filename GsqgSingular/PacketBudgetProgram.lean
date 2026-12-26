/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetMotionPath
public import GsqgSingular.PacketBudgetMotionAvailable
public import GsqgSingular.TrialChoiceProgram
public import GsqgSingular.LateGraphSolve

@[expose] public section

/-!
# Extraction for the cells used in the strip program

The projections and the coefficient table come from the same frozen
cell. The linear response is selected on the actual integer lattice.
No claim about the other terms of the nonlinear residual is needed.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter Set StripTimes MeasureTheory
open Horizontal.Capped (coeff)
open LateIteration (Tracked)
open LateGraph (Motion observation)
open TrialChoice (Program truncation clockPower energyOrder jetOrder)
open Propagator (StripProfile)
open Band (density)
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

universe u
variable {α ε R H C c d l η : ℝ} {φ : ℝ → ℝ} {T : ℕ → ℝ}
    [IsProbabilityMeasure (density φ)]
    {w : StripProfile α ε φ} {s : Band.Scales (α-1) R ε}
    {Z : Program w s c d T}

abbrev packetClock (α : ℝ) (A : Motion (nextScale l) (clockPower α)) :=
  A.clock α (energyOrder α) (jetOrder α)

def Responded (W : Z.Cell l) (A : Motion (nextScale l) (clockPower α))
    (U : LayerWork (packetClock α A) l H C ε 14) (v : ℝ) : Prop :=
  let b := energyOrder α
  let j := jetOrder α
  let O := observation w s 14
  ∃ F, A.Solver w s 14 b j Z.C W.proj W.dir F ∧
    ∃ V X : LayerWork (packetClock α A) l H C ε 14,
      A.Solution w (by decide) Z.profile b j O U V X (Motion.price φ α 14 Z.C) ∧
      coeff X = WeightedStep.projected (LateGraph.grid H l) (cap C l) F (coeff U) ∧
      ((packetClock α A).Z O).mass X ≤ v

theorem respond (W : Z.Cell l) (A : Motion (nextScale l) (clockPower α)) (hA : A.f = W.l)
    (U : LayerWork (packetClock α A) l H C ε 14) (σ : ℝ) (hη : 0 < η)
    (hu : (packetClock α A).Y (observation w s 14) U ≤
      η / (Motion.price φ α 14 Z.C + 1) * q l ^ σ) :
    (packetClock α A).Y (observation w s 14) U ≤ η * q l ^ σ ∧
      Responded W A U (η * q l ^ σ) := by
  let B := Motion.price φ α 14 Z.C
  have hb : 0 ≤ B := Motion.price_nonneg ..
  have hq := (Real.rpow_pos_of_pos (q_pos l) σ).le
  obtain ⟨F,hF⟩ := W.solvers A hA
  obtain ⟨V,X,hX,hproj⟩ := hF.solve (by decide : 0 < 14) Z.profile
    (show 0 ≤ cap C l from sq_nonneg _) U
  refine ⟨hu.trans (mul_le_mul_of_nonneg_right
    (div_le_self hη.le (le_add_of_nonneg_left hb)) hq),F,hF,V,X,hX,hproj,?_⟩
  have hb' : B * (η/(B+1)) ≤ η :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ η/(B+1))).trans_eq (mul_div_cancel₀ _ (by positivity))
  exact hX.graph.trans ((mul_le_mul_of_nonneg_left hu hb).trans
    ((mul_assoc B _ _).symm.le.trans (mul_le_mul_of_nonneg_right hb' hq)))

theorem program_extraction (Z : Program w s c d T)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (σ : ℝ) (hη : 0 < η) :
    ∀ᶠ l : ℝ in atTop, Nonempty (Z.Cell l) ∧ ∀ W : Z.Cell l,
      (∃ A : Motion (nextScale l) (clockPower α), A.f = W.l ∧ A.c₀ = c) ∧
      ∃ hZ : ∀ i k, Carrier.Regular ε (W.Z i k),
        ∀ {X : Type u} [TopologicalSpace X] {a : ℝ}
          {M : X → Motion (nextScale l) (clockPower α)},
          Motion.Parametric M a → (∀ x, (M x).f = W.l) → (∀ x, (M x).c₀ = c) →
          ∃! U : ∀ x, LayerWork (packetClock α (M x)) l H C ε 14,
            Tracked (Icc a 0) U ∧ ∀ x,
              IsResidual w (by decide) Z.profile H C (truncation α) hZ
                (M x) (energyOrder α) (jetOrder α) (U x) ∧
              (packetClock α (M x)).Y (observation w s 14) (U x) ≤ η * q l ^ σ ∧
              Responded W (M x) (U x) (η * q l ^ σ) := by
  have hE : 0 < clockPower α := by
    unfold TrialChoice.clockPower
    linarith only [exponent_large (zero_lt_one.trans w.lower) w.upper]
  have hp : 1 ≤ truncation α := (by decide : 1 ≤ 2).trans (degree_ge _)
  have he : 0 < η / (Motion.price φ α 14 Z.C + 1) :=
    div_pos hη (add_pos_of_nonneg_of_pos (Motion.price_nonneg ..) zero_lt_one)
  have ht := extraction_path.{u} w s (by decide : 0 < 14) Z.profile hp hH hC Z.rate.1
    hE Z.nonneg R d 0 1 Z.C₂ Z.C₁ Z.CQ (energyOrder α) σ he
  filter_upwards [Z.supported,tuned_motion s w.bump Z.rate,ht] with l hh hA hu
  refine ⟨hh.2,fun W => ⟨hA W.tuned,?_⟩⟩
  obtain ⟨hZ,hf⟩ := hu W.l W.f W.Z W.wave
  refine ⟨hZ,?_⟩
  intro X _ a M hM hω hc
  obtain ⟨U,hhU,_⟩ := hf hM hω (fun x => (hc x).symm.le) (jetOrder α)
  refine ⟨U,⟨hhU.1,fun x => ⟨(hhU.2 x).1,?_⟩⟩,?_⟩
  · exact respond W (M x) (hω x) (U x) σ hη (hhU.2 x).2
  · intro V hv
    funext x
    exact residual_unique (hv.2 x).1.2.2 (hhU.2 x).1.2.2

end GsqgSingular.PacketBudget
