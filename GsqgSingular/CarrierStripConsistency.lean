/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripDuty
public import GsqgSingular.CarrierStripGrid

@[expose] public section

/-!
# Compatibility of the actual response jets

The Taylor remainder and the full analytic response agree on every
common vertical coordinate, even when the kernel witnesses and time
weights are chosen separately at the two orders.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open GraphLevel.ErrorMode
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {α ε ω μ : ℝ} {m n p N : ℕ} {hN : 0 < N} {V W : Weights T}
    {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ}

def SameValues (u : Strip V (Mixed.first N hN) ε m)
    (v : Strip W (Mixed.first N hN) ε n) : Prop :=
  ∀ (i : ℤ) (t : T) (y : domain ε), indexValue V hN m i t y u = indexValue W hN n i t y v

variable {u u' : Strip V (Mixed.first N hN) ε m} {v v' : Strip W (Mixed.first N hN) ε n}

theorem SameValues.add (h : SameValues u v) (h' : SameValues u' v') :
    SameValues (u+u') (v+v') := by
  intro i t y
  rw [map_add,map_add,h i t y,h' i t y]

theorem SameValues.series {ι : Type*}
    {a : ι → Strip V (Mixed.first N hN) ε m} {b : ι → Strip W (Mixed.first N hN) ε n}
    (hu : HasSum a u) (hv : HasSum b v) (h : ∀ j, SameValues (a j) (b j)) :
    SameValues u v := by
  intro i t y
  exact ((indexValue V hN m i t y).hasSum hu).unique
    (((indexValue W hN n i t y).hasSum hv).congr_fun fun j => h j i t y)

theorem SameValues.lower (h : SameValues u v) (hn : n ≤ m)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (i : ℤ) (t : T) :
    derivativeCLM (domain ε) m (by omega : 0+n ≤ m) (coeff u ((i:ℝ)/N) t) =
      coeff v ((i:ℝ)/N) t := by
  obtain ⟨ha,hb⟩ := domain_geometry h₀ hε
  apply coord_zero_injective _ n ha hb
  refine ContinuousMap.ext fun y => ?_
  rw [coord_derivativeCLM]
  have he := h i t y
  rw [indexValue_eq,indexValue_eq,value_inside _ y.property,value_inside _ y.property] at he
  exact he

theorem wave_values (hN : 0 < N) (V W : Weights T) (m n : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (r : C(T, ℝ)) (p : ℕ) :
    SameValues (wave V (first N hN) m hZ r p) (wave W (first N hN) n hZ r p) := by
  intro i t y
  rw [indexValue_eq,indexValue_eq,
    first_ae.mp (coeff_wave V (first N hN) m hZ r p) i t y,
    first_ae.mp (coeff_wave W (first N hN) n hZ r p) i t y]

theorem omitted_values (hN : 0 < N) (V W : Weights T) (m n : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ) (r : C(T, ℝ)) (j : ℕ) :
    SameValues (omitted V (first N hN) m s H r j) (omitted W (first N hN) n s H r j) := by
  intro i t y
  rw [omitted,omitted,indexValue_eq,indexValue_eq,
    first_ae.mp (coeff_shellWave V (first N hN) m (s.potential H) r (j+(p+1))) i t y,
    first_ae.mp (coeff_shellWave W (first N hN) n (s.potential H) r (j+(p+1))) i t y]


section
variable [FirstCountableTopology T] {P : KernelData ε m} {Q : KernelData ε n}
    (A : P.Response V (Mixed.first N hN)) (B : Q.Response W (Mixed.first N hN))
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ) (r : C(T, ℝ))

theorem response_values
    (hu : HasSum (omitted V (first N hN) m s H r) (defect (first N hN) A s H r))
    (hv : HasSum (omitted W (first N hN) n s H r) (defect (first N hN) B s H r)) :
    SameValues (defect (first N hN) A s H r) (defect (first N hN) B s H r) ∧
    SameValues (A.apply (wave V (first N hN) m s.regular r p))
      (B.apply (wave W (first N hN) n s.regular r p)) := by
  have h := SameValues.series hu hv (omitted_values hN V W m n s H r)
  have he := h.add (wave_values hN V W m n (s.bundle_regular H) r p)
  rw [defect,defect,sub_add_cancel,sub_add_cancel] at he
  exact ⟨h,he⟩

end

section
variable {S L R C R' C' : ℝ} {V W : Weights (Time.J S)} {h : 0 ≤ S}
    {s : Solution α ε ω (L^(-40:ℝ)) φ f p Z} {H : Region α ε ω φ}
    {r : C(Time.J S, ℝ)} {P : KernelData ε m} {Q : KernelData ε n}

theorem Dynamics.consistent (u : Dynamics V hN h m s H r R C)
    (v : Dynamics W hN h n s H r R' C')
    (A : P.Response V (Mixed.first N hN)) (B : Q.Response W (Mixed.first N hN))
    (ha : P.α = α) (hc : P.c = GraphKernel.greenConstant α)
    (hχ : P.χ = fun _ => 1) (hq : P.q = fun y => (GraphLevel.signedDensity φ y : ℂ))
    (ha' : Q.α = α) (hc' : Q.c = GraphKernel.greenConstant α)
    (hχ' : Q.χ = fun _ => 1) (hq' : Q.q = fun y => (GraphLevel.signedDensity φ y : ℂ)) :
    SameValues (wave V (first N hN) m s.regular r p) (wave W (first N hN) n s.regular r p) ∧
    SameValues (defect (first N hN) A s H r) (defect (first N hN) B s H r) ∧
    SameValues (A.apply (wave V (first N hN) m s.regular r p))
      (B.apply (wave W (first N hN) n s.regular r p)) :=
  ⟨wave_values hN V W m n s.regular r p, response_values A B s H r
    (u.2 P A ha hc hχ hq).1 (v.2 Q B ha' hc' hχ' hq').1⟩

end
end GsqgSingular.Carrier.Lift
