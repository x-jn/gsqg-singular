/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripPhysical
public import GsqgSingular.CarrierStripClock
public import GsqgSingular.CarrierStripRemainder
public import GsqgSingular.CarrierStripUniqueness
public import GsqgSingular.CarrierExpansion

@[expose] public section

/-!
# Equality with the omitted potential on the complete lattice

First the physical potential is recovered at all points and times.
Uniqueness of the synthesis transfers the convergent tail identity to
the actual strip equation, including its mean.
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

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    {α ε ω μ Ω ρ B r₀ L : ℝ}
    {m n p N : ℕ} {ν : Measure ℝ} {V : Weights T} {hN : 0 < N}
    {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    {r : C(T, ℝ)} {D : KernelData ε m}

/-- Pointwise Taylor identity in a form insensitive to the choice of
vertical representative. -/
def Taylor (α ε ω : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff) (u : ℝ) : Prop :=
  ∀ x, ∀ y ∈ domain ε,
    HasSum (fun i : ℕ => (u:ℂ)^(i+(p+1)) *
      synth (form α ε ω φ p Z) (i+(p+1)) x y)
      ((potentialChange α ω φ p Z u x y:ℂ) -
        polynomial p (bundle α ε ω φ p Z) u x y)

section
variable [SigmaFinite ν] (hν : Integers ν) (R : D.Response V ν)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (res : Resolves α ε ω μ φ) (hf : Band.SmoothWave ε φ (α-1) ω μ f)
    (hα : D.α = α) (hc : D.c = GraphKernel.greenConstant α)
    (hχ : D.χ = fun _ => 1) (hq : D.q = fun y => (GraphLevel.signedDensity φ y : ℂ))
    (hw : ∀ t, V.w t ≤ 1) (hω : ∀ t, V.ω t = ω)
    (hu : ‖wave V hν m s.regular r p‖ ≤ 1/32)

include H res hf hα hc hχ hq hw hω hu

theorem sample_apply (t : T) (x : ℝ) (y : domain ε) :
    sample V ν m t x y (R.apply (wave V hν m s.regular r p)) =
      (potentialChange α ω φ p Z (r t) x y:ℂ) := by
  have hK : GraphKernel.Agrees (GraphKernel.potential α (GraphKernel.greenConstant α))
      D.α D.c D.χ := by
    rw [hα, hc, hχ]
    exact GraphKernel.agrees_full _ _
  have h := R.identity hq hK (hw t) hu (displacement_measurable s.regular p (r t))
    (represents_wave V hν m r s H res hf t) (x,y) y.property
  rw [hω] at h
  exact h

theorem sample_defect (t : T) (x : ℝ) (y : domain ε) :
    sample V ν m t x y (defect hν R s H r) =
      (potentialChange α ω φ p Z (r t) x y:ℂ) -
        polynomial p (bundle α ε ω φ p Z) (r t) x y := by
  rw [defect, map_sub, sample_wave, sample_apply hν R s H res hf hα hc hχ hq hw hω hu]

theorem defect_from_series (hinj : Separates V ν ε m)
    (ht : ∀ t, Taylor α ε ω φ p Z (r t))
    (hs : Summable (omitted V hν m s H r)) :
    HasSum (omitted V hν m s H r) (defect hν R s H r) := by
  apply hs.hasSum_iff.mpr
  apply hinj
  intro t x y
  rw [sample_defect hν R s H res hf hα hc hχ hq hw hω hu]
  exact omitted_value hν s H t x y hs.hasSum (ht t x y y.property)

end

section First
variable (R : D.Response V (Mixed.first N hN))
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (res : Resolves α ε ω μ φ) (hf : Band.SmoothWave ε φ (α-1) ω μ f)
    (hα : D.α = α) (hc : D.c = GraphKernel.greenConstant α)
    (hχ : D.χ = fun _ => 1) (hq : D.q = fun y => (GraphLevel.signedDensity φ y : ℂ))
    (hw : ∀ t, V.w t = 1) (hω : ∀ t, V.ω t = ω)
    (hu : ‖wave V (first N hN) m s.regular r p‖ ≤ 1/32)

include res hf hα hc hχ hq hw hω hu

theorem first_defect (huω : ω ≤ Ω) (hρ : ∀ t, V.ρ t ≤ ρ)
    (hB : 1 ≤ B) (hr₀ : 0 ≤ r₀) (hr : ∀ t, |r t| ≤ r₀)
    (ht : ∀ t, Taylor α ε ω φ p Z (r t))
    (hs : Summable (PacketBudget.remainderMass p ε ρ B r₀ m m (form α ε ω φ p Z))) :
    let e := defect (first N hN) R s H r
    HasSum (omitted V (first N hN) m s H r) e ∧
    KernelData.Hermitian e ∧ Reflected 1 e ∧
      ‖e‖ ≤ (1+Ω)^m * ∑' i, PacketBudget.remainderMass p ε ρ B r₀ m m
        (form α ε ω φ p Z) i := by
  intro e
  obtain ⟨ha,hb⟩ := omitted_bound (first N hN) m s H
    (fun t => (hω t).trans_le huω) (H.scale.trans huω) hρ hB hr₀ hw hr hs
  have he := defect_from_series (first N hN) R s H res hf hα hc hχ hq
    (fun t => (hw t).le) hω hu (separates_first V m hN H.small H.upper) ht ha.of_norm
  obtain ⟨h₁,h₂⟩ := symmetry_omitted_first s H res hf he
  exact ⟨he,h₁,h₂,(congrArg norm he.tsum_eq.symm).trans_le hb⟩

end First

end GsqgSingular.Carrier.Lift
