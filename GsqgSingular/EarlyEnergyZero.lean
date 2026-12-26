/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyUniform
public import GsqgSingular.EarlyEnergyPrefix

@[expose] public section

/-!
# The residual with literal zero extension of the exterior fields

Only values on the active vertical set can enter the equation.
Truncating both fields at the boundary of the physical band leaves
the entire residual unchanged, including its spatial derivatives at
the two edges. We also record boundedness before taking suprema.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped ContDiff
namespace GsqgSingular.EarlyEnergy
open GlobalEnergy (Word jet indices indices_length)
open PacketBudget (boxSize)
open StripTimes (nextScale)

variable {i : ℕ} {w : Word} {R C : ℝ} {f : Field}

/-- The band on which the two exterior velocities are evaluated. -/
def exteriorBand : Set Point := {z | 1/2 ≤ |z.2| ∧ |z.2| ≤ 3/2}

def zeroExtend (V : Velocity) : Velocity := fun t => exteriorBand.indicator (V t)

theorem StripBound.bddAbove (hf : StripBound i R C f) (hw : w.length ≤ i) :
    BddAbove (Set.range (fun x : strip R => |jet 1 w f x|)) := by
  refine ⟨C,?_⟩
  rintro _ ⟨x,rfl⟩
  exact (hf.point _ x.property).bound w hw

namespace Stream
variable {s : Stream} {p : Tuning} {l S t : ℝ} {W : Path} {V U : Velocity}

theorem residual_extend (s : Stream) (p : Tuning) (l : ℝ) (W : Path)
    (V U : Velocity) (hW : EarlyProfile.Margins (W t)) :
    s.residual p l W (zeroExtend V) (zeroExtend U) t = s.residual p l W V U t := by
  funext x
  by_cases hx : band x
  · have h : x ∈ exteriorBand := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    simp only [residual,Input.residual,zeroExtend,Set.indicator_of_mem h]
  simp only [residual,Input.residual,outside_gradient hW hx]
  rfl

theorem EarlyBounds.extended (h : s.EarlyBounds p l S W i)
    (ht : t ∈ Icc 0 S) (hc : s.ComparisonAt p l t V U i) :
    let R := boxSize p.α l
    let A := s.residual p l W (zeroExtend V) (zeroExtend U) t
    (∀ w ∈ indices i, IntegrableOn (fun x => (jet 1 w A x)^2) (strip R) ∧
      BddAbove (Set.range (fun x : strip R => |jet 1 w A x|))) ∧
    localCb i R A + localSobolev i R A ≤ exp (-250*p.M l) := by
  rw [residual_extend s p l W V U (h.margins _ ht)]
  have he := (h.residual _ ht V U hc).1
  exact ⟨fun w hw => ⟨he.integrable (indices_length hw),he.bddAbove (indices_length hw)⟩,
    h.combined ht hc⟩

theorem Control.sup_small (h : s.Control p l W S) (hS : 0 ≤ S) (hi : i ≤ p.m) :
    (⨆ t : Icc 0 S, sobolev i ((W-s.Wb) t)) ≤ exp (-(p.c/2)*nextScale l) := by
  let : Nonempty (Icc 0 S) := ⟨⟨0,le_rfl,hS⟩⟩
  exact ciSup_le fun t => h.small _ t.property _ hi

theorem EarlyBounds.sup_error (h : s.EarlyBounds p l S W i)
    (hS : 0 ≤ S) (hx : s.Exterior p l S V U i) :
    let E := s.residual p l W (zeroExtend V) (zeroExtend U)
    let R := boxSize p.α l
    (⨆ t : Icc 0 S, (localCb i R (E t) + localSobolev i R (E t))) ≤ exp (-250*p.M l) := by
  let : Nonempty (Icc 0 S) := ⟨⟨0,le_rfl,hS⟩⟩
  exact ciSup_le fun t => (h.extended (V := V) (U := U) t.property
    ⟨hx.old _ t.property,hx.young _ t.property⟩).2

end Stream

end GsqgSingular.EarlyEnergy
