/- Jianuo Xu, 2026. CC BY 4.0. Uses the strip time change from
   x-jn/gsqg-blowup, Gsqg/TimeChange.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.TimeChange
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# Transport between physical and strip time

The inverse is used only on its verified range. The integral identities
include integrability, and the chain rules hold within the closed slabs.
-/

noncomputable section
namespace GsqgSingular.TimeChange.Change

open Set Filter MeasureTheory

variable {a T : ℝ} {v : ℝ → ℝ} (h : Change a T v)
include h

theorem forward : MapsTo (clock T v) (Icc a T) (span a T v) := by
  rw [← h.onto]
  exact mapsTo_image _ _

theorem inverse_onto : physical a T v '' span a T v = Icc a T :=
  Subset.antisymm (image_subset_iff.mpr h.back)
    (fun t ht => ⟨clock T v t,h.forward ht,h.left ht⟩)

theorem inverse_strict : StrictMonoOn (physical a T v) (span a T v) := by
  intro s hs t ht hst
  by_contra! hts
  have hi := h.strict.monotoneOn (h.back ht) (h.back hs) hts
  rw [h.right ht,h.right hs] at hi
  exact hst.not_ge hi

/-- Exceptional sets in strip time pull back to exceptional sets in
physical time. The converse is `Change.transfer_ae`. -/
theorem push_ae {P : ℝ → Prop}
    (hp : ∀ᵐ s ∂volume, s ∈ span a T v → P s) :
    ∀ᵐ t ∂volume, t ∈ Icc a T → P (clock T v t) := by
  let Z := {s | ¬ (s ∈ span a T v → P s)}
  have hz : volume Z = 0 := ae_iff.mp hp
  have hdiff : DifferentiableOn ℝ (physical a T v) Z := by
    have hsub : Z ⊆ span a T v := fun s hs =>
      of_not_not (fun hn => hs (fun h' => (hn h').elim))
    exact fun s hs => ((h.inverse_derivative s (hsub hs)).mono hsub).differentiableWithinAt
  apply ae_iff.mpr
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff hz)
  intro t ht
  change ¬ (t ∈ Icc a T → P (clock T v t)) at ht
  have hm : t ∈ Icc a T := by by_contra hn; exact ht (fun h' => (hn h').elim)
  exact ⟨clock T v t,fun hz' => ht (fun _ => hz' (h.forward hm)), h.left hm⟩

section Vector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ → E} {d : E}

/-- Differentiate a strip profile along the physical clock. -/
theorem push {t : ℝ} (ht : t ∈ Icc a T)
    (hd : HasDerivWithinAt F d (span a T v) (clock T v t)) :
    HasDerivWithinAt (F ∘ clock T v) (v t • d) (Icc a T) t :=
  hd.scomp t (h.derivative t ht) h.forward

/-- Differentiate a physical profile along the inverse strip clock. -/
theorem pull_vector {s : ℝ} (hs : s ∈ span a T v)
    (hd : HasDerivWithinAt F d (Icc a T) (physical a T v s)) :
    HasDerivWithinAt (F ∘ physical a T v) ((v (physical a T v s))⁻¹ • d) (span a T v) s :=
  hd.scomp s (h.inverse_derivative s hs) h.back

/-- The forward substitution, including the integrability of the
weighted physical integrand. -/
theorem substitution [CompleteSpace E] (hF : IntegrableOn F (span a T v)) :
    IntegrableOn (fun t => v t • F (clock T v t)) (Icc a T) ∧
    (∫ t in Icc a T, v t • F (clock T v t)) = ∫ s in span a T v, F s := by
  rw [← h.onto] at hF ⊢
  exact ⟨(integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      measurableSet_Icc h.derivative h.strict.monotoneOn F).mp hF,
    (integral_image_eq_integral_deriv_smul_of_monotoneOn
      measurableSet_Icc h.derivative h.strict.monotoneOn F).symm⟩

/-- The reverse substitution, with the full inverse Jacobian. -/
theorem inverse_substitution [CompleteSpace E] (hF : IntegrableOn F (Icc a T)) :
    IntegrableOn (fun s => (v (physical a T v s))⁻¹ • F (physical a T v s)) (span a T v) ∧
    (∫ s in span a T v, (v (physical a T v s))⁻¹ • F (physical a T v s)) =
      ∫ t in Icc a T, F t := by
  have hm : MeasurableSet (span a T v) := measurableSet_Icc
  have hd : ∀ s ∈ span a T v, HasDerivWithinAt (physical a T v)
      ((fun z => (v (physical a T v z))⁻¹) s) (span a T v) s := h.inverse_derivative
  rw [← h.inverse_onto] at hF ⊢
  exact ⟨(integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      (f' := fun s => (v (physical a T v s))⁻¹) hm hd h.inverse_strict.monotoneOn F).mp hF,
    (integral_image_eq_integral_deriv_smul_of_monotoneOn
      (f' := fun s => (v (physical a T v s))⁻¹) hm hd h.inverse_strict.monotoneOn F).symm⟩

end Vector

/-- At fixed vertical coordinate Y, pull a graph profile back by
(s,x) = (s(t), λ(t)X). The term 2χX in the physical transport cancels
exactly against the derivative of the horizontal frequency. The remaining
shear is the actual b_* divided by ν, with no use of b₀'. -/
theorem horizontal_transport {t f χ X Y bstar : ℝ} {g : ℝ → ℝ}
    {W : ℝ × ℝ → ℝ} {D : (ℝ × ℝ) →L[ℝ] ℝ}
    (ht : t ∈ Icc a T) (hg : 0 < g t)
    (hd : HasDerivWithinAt g (χ * g t) (Icc a T) t)
    (hW : HasFDerivWithinAt W D (span a T v ×ˢ univ) (clock T v t, freq f T g t * X)) :
    let lam := freq f T g t
    let dt := D (v t, -2 * χ * lam * X)
    let dx := D (0, lam)
    HasDerivWithinAt (fun u => W (clock T v u, freq f T g u * X)) dt (Icc a T) t ∧
    HasDerivAt (fun z => W (clock T v t, lam * z)) dx X ∧
    dt + (2 * χ * X + bstar * Y) * dx =
      v t * (D (1, 0) + lam * (bstar / v t) * Y * D (0, 1)) := by
  have hp := h.pos _ ht
  have hpath := (h.derivative _ ht).prodMk ((freq_derivative (χ := fun _ => χ) f T hg hd).mul_const X)
  have hline : HasDerivAt (fun z => (clock T v t, freq f T g t * z)) (0,freq f T g t) X :=
    (hasDerivAt_const X _).prodMk (hasDerivAt_const_mul (x := X) (freq f T g t))
  refine ⟨hW.comp_hasDerivWithinAt (t := span a T v ×ˢ (univ : Set ℝ)) t hpath (fun u hu => ⟨h.forward hu,mem_univ _⟩),
    hasDerivWithinAt_univ.mp (hW.comp_hasDerivWithinAt (t := span a T v ×ˢ (univ : Set ℝ)) X hline.hasDerivWithinAt
      (fun _ _ => ⟨h.forward ht,mem_univ _⟩)), ?_⟩
  have linear (x y : ℝ) : D (x,y) = x * D (1,0) + y * D (0,1) := by
    have he : (x,y) = x • ((1,0) : ℝ × ℝ) + y • ((0,1) : ℝ × ℝ) := by ext <;> simp
    rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [linear _ _,linear 0 (freq f T g t)]
  field_simp
  ring

end GsqgSingular.TimeChange.Change
