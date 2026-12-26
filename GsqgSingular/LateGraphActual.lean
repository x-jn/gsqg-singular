/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphPrices
public import GsqgSingular.PropagatorWindowTrace

@[expose] public section

/-!
# Primitive and operator prices on a physical motion

The powers in the initial and tiny-mode estimates agree with the two
linear trace bounds. A single power of Q controls the velocity, the
primitive, and the part of the commutator left after geometric gains.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 680000
open Set Filter Real
namespace GsqgSingular.LateGraph
open Horizontal VerticalJet StripTimes Propagator Hyperplane PacketBudget
open Propagator.StripProfile (traceDegree)

variable {L E α ε Q C : ℝ} {φ : ℝ → ℝ} {m : ℕ}
  (w : StripProfile α ε φ) (hm : 0 < m)
  (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q) (b c : ℕ)

namespace Motion
variable (A : Motion L E)

def full := (A.stretch α b c).full w hm hp A.shearPath

def cut {χ : ℝ → ℝ} (hχ : GraphKernel.Window χ) (d : ℝ) :=
  (A.stretch α b c).truncated w hm hp A.shearPath hχ d

def speed (C : ℝ) := (A.stretch α b c).velocityCost (A.full w hm hp b c) C

def initialPrice (α : ℝ) (m : ℕ) (L E : ℝ) := scaleQ L ^ traceDegree α m ⌈E⌉₊
def tinyPrice (L E : ℝ) := scaleQ L ^ (31*⌈E⌉₊+201)

def lengthPrice (C : ℝ) := (A.clock α b c).primitiveCost m C
  (initialPrice α m L E) (tinyPrice L E) (A.speed w hm hp b c C)

def gain (B₀ B₁ C : ℝ) (n : ℕ) :=
  (A.stretch α b c).commCost (Moving.Stretch.data w hm hp) B₀ B₁
    (A.full w hm hp b c).cost C (A.lengthPrice w hm hp b c C) n

def allowanceLoss (C : ℝ) :=
  L^45 * C + (√2+((m:ℝ)+1)) * A.lengthPrice w hm hp b c C

end Motion

namespace Range
variable (I : Range)

theorem bound_shear :
    I.Bounded (E := E) (fun _ A => ‖A.shearPath‖) :=
  (I.bound_q.pow ⌈E⌉₊).mono (fun _ A _ => ⟨norm_nonneg _,A.shear_bound⟩)

theorem bound_operator :
    I.Bounded (E := E) (fun _ A => (A.full w hm hp b c).cost) := by
  have hx := I.bound_one (E := E) α b c m (Moving.Stretch.data w hm hp).cost_nonneg
  have hv := (I.bound_shear (E := E)).mul (I.bound_const (norm_nonneg (w.heightJet m)))
  have hh := (I.bound_const (by
    exact sub_nonneg.mpr (one_le_pow₀ (by norm_num)) : 0 ≤ (2:ℝ)^(m+1)-1)).mul hv
  exact (hx.add hh).mono (fun _ A _ => ⟨(A.full w hm hp b c).nonneg,
    (A.stretch α b c).cost_bound w hm hp A.shearPath⟩)

theorem bound_speed (hC : 0 ≤ C) :
    I.Bounded (E := E) (fun _ A => A.speed w hm hp b c C) :=
  (I.bound_scale α b c).mul (((I.bound_operator w hm hp b c).mul
    ((I.bound_jet α b c m).mul (I.bound_const hC))).add (I.bound_work α b c m))

theorem bound_length (hC : 0 ≤ C) :
    I.Bounded (E := E) (fun _ A => A.lengthPrice w hm hp b c C) :=
  I.bound_primitive α b c m (I.bound_q.pow (31*⌈E⌉₊+201))
    (I.bound_q.pow (traceDegree α m ⌈E⌉₊)) (I.bound_speed w hm hp b c hC) hC

theorem bound_gain {M B₀ B₁ : ℝ} (hC : 0 ≤ C) (hM : 0 < M) (hB : 0 ≤ B₀) (hB' : 0 ≤ B₁) :
    I.Bounded (E := E) (fun l A =>
      A.gain w hm hp b c B₀ B₁ C (rounds (mass M l))) :=
  I.bound_comm α b c m (I.bound_operator w hm hp b c) (I.bound_length w hm hp b c hC)
    (Moving.Stretch.data w hm hp) hC hM hB hB'

theorem bound_room (hC : 0 ≤ C) :
    I.Bounded (E := E) (fun _ A => A.allowanceLoss w hm hp b c C) :=
  ((I.bound_L.pow 45).mul (I.bound_const hC)).add
    ((I.bound_const (by positivity : 0 ≤ √2+((m:ℝ)+1))).mul (I.bound_length w hm hp b c hC))

theorem bound_pair (hC : 0 ≤ C) :
    I.Bounded (E := E) (fun _ A =>
      2 * (A.lengthPrice w hm hp b c C + A.speed w hm hp b c C)) :=
  (I.bound_const (by norm_num : (0:ℝ) ≤ 2)).mul ((I.bound_length w hm hp b c hC).add
    (I.bound_speed w hm hp b c hC))

end Range
end GsqgSingular.LateGraph
