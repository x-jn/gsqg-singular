/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphContinuity
public import GsqgSingular.SlowGraphModes

@[expose] public section

/-!
# Continuity of the physical Fourier integrals

In the difference of two graphs the horizontal frequency weight is
measured with the clock of the first graph. The convergence theorem
applies to both orientations of this difference.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.SlowGraph.Parameter
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {T ε R b ρ H A B l α lo hi : ℝ} {G : Grid} {m a : ℕ}
    {Z : Type*} {C : Z → Clock T} {u : ∀ z, (C z).Paths G (domain ε) m}

def physicalGapAt (C : Z → Clock T) (G : Grid) (ε : ℝ) (m : ℕ)
    (F : Z → GraphLevel.Event → ℝ) (ρ b : ℝ) (j : ℤ) (z : Z × Z) :=
  (C z.1).physicalWeight ε m ρ b (G.freq j) (fun t =>
    Clock.hat G (F z.1) t j - Clock.hat G (F z.2) t j)


theorem represents_difference (he : 0 < ε) (he' : ε ≤ 1/10)
    (hu : ∀ z, Clock.RealOdd (u z)) (j : ℤ) (z : Z × Z) (t : Time T) :
    RepresentsMode ((coeff (u z.1) j - coeff (u z.2) j) t)
      (Clock.hat G (Clock.graphPath (u z.1)) t j -
        Clock.hat G (Clock.graphPath (u z.2)) t j) := by
  refine representsMode he he' fun y => ?_
  rw [sub_apply,map_sub,sub_apply,Pi.sub_apply,
    (hu z.1).fourier,(hu z.2).fourier]

theorem physicalGapAt_eq (he : 0 < ε) (he' : ε ≤ 1/10)
    (hu : ∀ z, Clock.RealOdd (u z)) (ρ b : ℝ) :
    physicalGapAt C G ε m (fun z => Clock.graphPath (u z)) ρ b = gapAt C u ρ b := by
  funext j z
  exact Clock.physicalWeight_eq (C z.1) (v := coeff (u z.1) j - coeff (u z.2) j)
    (F := fun t => Clock.hat G (Clock.graphPath (u z.1)) t j -
      Clock.hat G (Clock.graphPath (u z.2)) t j)
    (represents_difference he he' hu j z) ρ b (G.freq j)


namespace Inputs
variable [TopologicalSpace Z] {P : Profile α ε m}
    {S : Z → Strip T H l} {X : Z → C(Time T, PreparedOld.Input α B l)}
    (d : Inputs S X lo hi) (h : Prepared P A H B lo hi R a l)

def differenceMode (ρ b : ℝ) :=
  physicalGapAt (fun z => (S z).clock α A h.large) (PreparedOld.grid H l) ε m
    (fun z => Clock.graphPath (d.response h z)) ρ b

def physicalDistance (ρ b : ℝ) (z : Z × Z) := ∑' j : ℤ, d.differenceMode h ρ b j z

theorem differenceMode_eq (ρ b : ℝ) :
    d.differenceMode h ρ b = gapAt (fun z => (S z).clock α A h.large)
      (d.response h) ρ b := by
  have hu (z : Z) : Clock.RealOdd (d.response h z) := by
    have hv := h.selected (S z) (d.lower z) (d.upper z) (X z)
    unfold Strip.selected at hv
    exact hv.parity
  exact physicalGapAt_eq P.positive P.small hu ρ b

theorem physicalDistance_eq (ρ b : ℝ) :
    d.physicalDistance h ρ b = d.distance h ρ b := by
  funext z
  simp only [physicalDistance,d.differenceMode_eq,distance,gap]


theorem physical_uniform [FirstCountableTopology Z]
    (hR : 1 ≤ R) (hρ : ρ+1 ≤ R) (hm : m ≤ a) (hb : b ≤ a) :
    Continuous (d.physicalDistance h ρ b) ∧
    (∀ z, HasSum (fun j => d.differenceMode h ρ b j z) (d.physicalDistance h ρ b z)) ∧
    ∀ z, Tendsto (fun z' => d.physicalDistance h ρ b (z',z)) (𝓝 z) (𝓝 0) ∧
      Tendsto (fun z' => d.physicalDistance h ρ b (z,z')) (𝓝 z) (𝓝 0) := by
  rw [d.physicalDistance_eq,d.differenceMode_eq]
  obtain ⟨hc,hs,ht⟩ := d.uniform h hR hρ hm hb
  exact ⟨hc,fun z => (hs z).hasSum,ht⟩

end Inputs
end GsqgSingular.SlowGraph.Parameter
