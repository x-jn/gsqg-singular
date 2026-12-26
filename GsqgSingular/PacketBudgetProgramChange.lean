/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetProgram
public import GsqgSingular.PacketBudgetResponse

@[expose] public section

/-!
# Changing a larger potential by the extracted term

Fixing the cell projection is essential. The same estimate then
holds with an arbitrary additive background in the work space.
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

variable {α ε R H C c d l η : ℝ} {φ : ℝ → ℝ} {T : ℕ → ℝ}
    [IsProbabilityMeasure (density φ)]
    {w : StripProfile α ε φ} {s : Band.Scales (α-1) R ε}
    {Z : Program w s c d T}

theorem Responded.change {W : Z.Cell l} {A : Motion (nextScale l) (clockPower α)}
    {U : LayerWork (packetClock α A) l H C ε 14} {v : ℝ} (h : Responded W A U v) :
    let b := energyOrder α
    let j := jetOrder α
    let hm : 0 < (14:ℕ) := by decide
    let hK : 0 ≤ cap C l := sq_nonneg _
    let O := observation w s 14
    ∃ F, ∃ p : A.Solver w s 14 b j Z.C W.proj W.dir F,
    ∀ N : LayerWork (packetClock α A) l H C ε 14,
      let X := p.pickGraph hm Z.profile hK (U+N) - p.pickGraph hm Z.profile hK N
      let V := p.pick hm Z.profile hK (U+N) - p.pick hm Z.profile hK N
      let D := p.pickVelocity hm Z.profile hK (U+N) - p.pickVelocity hm Z.profile hK N
      A.Solution w hm Z.profile b j O U V X (Motion.price φ α 14 Z.C) ∧
      A.right w hm Z.profile b j U X = D ∧
      ((packetClock α A).Z O).mass X ≤ v := by
  intro b j hm hK O
  obtain ⟨F,p,_,X,_,hX,hcost⟩ := h
  have he : p.pickGraph hm Z.profile hK U = X := by
    refine Horizontal.Capped.ext fun k => ?_
    rw [p.pick_coeff,hX]
  refine ⟨F,p,fun N => ?_⟩
  have hs := selected_change p hm Z.profile hK U N
  refine ⟨hs.1,hs.2,?_⟩
  rw [← selected_graph_sub,add_sub_cancel_right,he]
  exact hcost

end GsqgSingular.PacketBudget
