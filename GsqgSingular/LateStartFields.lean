/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungPacket

@[expose] public section

/-!
# Localized packet and packet at a fixed amplitude
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open PreparedYoung.Packet

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def pureWave (p : ℕ) (z : ℂ) (Z : ℕ → X) := ∑ j ∈ Finset.Icc 1 p, z^j • Z j

def pureTail (p : ℕ) (z : ℂ) (Z : ℕ → X) := ∑ j ∈ Finset.Icc 2 p, z^j • Z j

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {W : Weights T} {K ρ : ℝ} {G : Grid} {E : Set ℝ} [CompactSpace E]
    {m : ℕ}

def localized (a : Admissible W K ρ) (Δ : ℝ) (p : ℕ) (Z : ℕ → Paths G K W E m) :=
  ∑ j ∈ Finset.Icc 1 p, layer a Δ j (Z j)

end GsqgSingular.LateStart
