/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationSpace
public import GsqgSingular.LateGraphPrimitive
public import GsqgSingular.LateTraceField
public import GsqgSingular.Horizontal.LatticeReal

@[expose] public section

/-!
# Physical modulus for high-order initial traces

Take differences after putting the two solutions on one interval.
The lower-order synthesis only identifies the value on the two bands.
The difference bound at the requested order uses a separate lifted jet
for each Fourier mode.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open GraphLevel GraphLevel.ErrorMode
open scoped LateGraph.Moving
open LateProfile.Initial (same_value raised_bound)

variable {X : Type*} [TopologicalSpace X] {Q : X → Moving} {a ε K : ℝ}
  {G : Grid} {m n : ℕ}

theorem pad_left {P : Moving} (u : P.Paths G K (domain ε) m)
    (ha : a ≤ P.a) (ht : a ≤ 0) (j : ℤ) :
    coeff (pad (Icc a 0) u) j ⟨a,left_mem_Icc.mpr ht⟩ = coeff u j P.left := by
  rw [pad_apply,projIcc_of_le_left _ ha]
  rfl

def JetContinuous (ε : ℝ) (n : ℕ) (f : X → Field) : Prop :=
  (∀ x, ∃ B, Estimates.Bounded (Estimates.domain ε) n B (f x)) ∧
  ∀ x, ∃ δ : X → ℝ, Continuous δ ∧ δ x = 0 ∧
    ∀ y, Estimates.Bounded (Estimates.domain ε) n (δ y) (f y - f x)

theorem finite_modulus {S : Set ℤ} (hS : S.Finite)
    (he : 0 < ε) (hu : ε ≤ 1/10) (ha : ∀ x, a ≤ (Q x).a)
    {u : ∀ x, (Q x).Paths G K (domain ε) m}
    {g : X → ℤ → Jet (domain ε) n}
    (hv : ∀ x j (b : domain ε), value 0 (g x j) b = value 0 (coeff (u x) j (Q x).left) b)
    (hc : ∀ j, Continuous (fun x => g x j)) (hz : ∀ x j, j ∉ S → g x j = 0) :
    JetContinuous ε n (fun x => Capped.field (u x) (Q x).left) := by
  let J := hS.toFinset
  constructor
  · intro x
    have h₀ (j : ℤ) (hj : j ∉ J) : Time.startWeight G.N n (g x) j = 0 := by
      have hh : j ∉ S := by simpa only [J,Set.Finite.mem_toFinset] using hj
      rw [Time.startWeight,hz x j hh,norm_zero,mul_zero]
    refine ⟨_,raised_bound (X := u x) (t := (Q x).left) he hu ?_ (g := g x) (hv x)
      (summable_of_ne_finset_zero h₀) le_rfl⟩
    intro z _
    change _ = Capped.field (u x) (Q x).left z
    unfold Capped.field KernelData.graph
    rw [Weights.synth_atTime,synth_plain]
  intro x
  let δ := fun y => ∑ j ∈ J, Time.startWeight G.N n (g y - g x) j
  refine ⟨fun y => 4^n * δ y,?_,?_,?_⟩
  · refine continuous_const.mul (continuous_finsetSum J fun j _ => ?_)
    exact continuous_const.mul ((hc j).sub continuous_const).norm
  · refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun j _ => ?_))
    rw [Time.startWeight,Pi.sub_apply,sub_self,norm_zero,mul_zero]
  intro y
  have ht := (ha x).trans (Q x).interval
  let t : Icc a 0 := ⟨a,left_mem_Icc.mpr ht⟩
  let v := fun z => pad (Icc a 0) (u z)
  have hv' (z : X) (j : ℤ) : coeff (v z) j t = coeff (u z) j (Q z).left :=
    pad_left (u z) (ha z) ht j
  have hg (z : X) (p : Point) (hp : p.2 ∈ domain ε) :
      (value 0 (synth G 0 (uniform (Icc a 0)) (domain ε) m p.1 t (v z)) p.2).re =
        Capped.field (u z) (Q z).left p := by
    unfold Capped.field KernelData.graph
    rw [Weights.synth_atTime,synth_plain]
    refine congrArg Complex.re (same_value (X := v z) (t := t)
      (Y := u z) (s := (Q z).left) ?_ p.1 ⟨p.2,hp⟩)
    intro j b
    rw [hv']
  have h0 (j : ℤ) (hj : j ∉ J) : Time.startWeight G.N n (g y - g x) j = 0 := by
    have hh : j ∉ S := by simpa only [J,Set.Finite.mem_toFinset] using hj
    rw [Time.startWeight,Pi.sub_apply,hz y j hh,hz x j hh,sub_self,norm_zero,mul_zero]
  refine raised_bound (X := v y - v x) (t := t) he hu ?_ (g := g y - g x) ?_
    (summable_of_ne_finset_zero h0) (tsum_eq_sum h0).le
  · intro p hp
    rw [map_sub,value_sub,Pi.sub_apply,Complex.sub_re,hg y p hp,hg x p hp]
    rfl
  · intro j b
    rw [Pi.sub_apply,value_sub,coeff_sub,sub_apply,value_sub,hv',hv',
      Pi.sub_apply,Pi.sub_apply,hv y j b,hv x j b]

theorem lifted_modulus (he : 0 < ε) (hu : ε ≤ 1/10) (ha : ∀ x, a ≤ (Q x).a)
    {u : ∀ x, (Q x).Paths G K (domain ε) m}
    {g : X → ℤ → Jet (domain ε) n}
    (hv : ∀ x j, value 0 (g x j) = value 0 (coeff (u x) j (Q x).left))
    (hc : ∀ j, Continuous (fun x => g x j)) (hz : ∀ x j, j ∉ active G K → g x j = 0) :
    JetContinuous ε n (fun x => Capped.field (u x) (Q x).left) := by
  exact finite_modulus (Q := Q) (u := u) (g := g) (active_finite G K) he hu ha
    (fun x j b => congrFun (hv x j) b) hc hz

end GsqgSingular.LateIteration
