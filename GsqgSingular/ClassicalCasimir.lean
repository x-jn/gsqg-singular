/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.ClassicalCasimirTest
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

@[expose] public section

/-!
# The scalar law of a classical solution

Two real tests give each complex-valued Casimir. Uniqueness of
characteristic functions identifies the distribution on the angular
cell. In particular all nonnegative moments are actual integrals,
including at either end of the closed time interval.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.ClassicalSolution

variable {α S t p : ℝ} {f : Field} {θ : Path} {u : Velocity}

private theorem initial_continuous (h : ClassicalSolution α f S θ u) : Continuous f := by
  rw [← h.initial]
  exact (h.slice (left_mem_Icc.mpr h.positive.le)).1.continuous

/-- Real and imaginary parts of a classical test. -/
theorem casimir_complex {Φ : ℝ → ℂ} (h : ClassicalSolution α f S θ u)
    (ht : t ∈ Icc 0 S) (hΦ : ContDiff ℝ 1 Φ) :
    (∫ x in cell, Φ (θ t x)) = ∫ x in cell, Φ (f x) := by
  have hi : IntegrableOn (fun x => Φ (θ t x)) cell :=
    (hΦ.continuous.comp (h.slice ht).1.continuous).continuousOn.integrableOn_compact
      Gradient.cell_compact
  have hj : IntegrableOn (fun x => Φ (f x)) cell :=
    (hΦ.continuous.comp h.initial_continuous).continuousOn.integrableOn_compact
      Gradient.cell_compact
  have hc (L : ℂ →L[ℝ] ℝ) :
      L (∫ x in cell, Φ (θ t x)) = L (∫ x in cell, Φ (f x)) := by
    rw [← L.integral_comp_comm hi, ← L.integral_comp_comm hj]
    exact h.casimir ht (L.contDiff.comp hΦ)
  exact Complex.ext (hc Complex.reCLM) (hc Complex.imCLM)

/-- The entire distribution is preserved, including any atoms. -/
theorem distribution (h : ClassicalSolution α f S θ u) (ht : t ∈ Icc 0 S) :
    Measure.map (θ t) (volume.restrict cell) = Measure.map f (volume.restrict cell) := by
  have : IsFiniteMeasure (volume.restrict cell) :=
    isFiniteMeasure_restrict.mpr Gradient.cell_compact.measure_ne_top
  apply Measure.ext_of_charFun
  funext ξ
  let Φ := fun x : ℝ => Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I)
  have hΦ : ContDiff ℝ 1 Φ :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp
  rw [charFun_apply_real, charFun_apply_real]
  change (∫ x, Φ x ∂Measure.map (θ t) (volume.restrict cell)) =
    ∫ x, Φ x ∂Measure.map f (volume.restrict cell)
  rw [integral_map (h.slice ht).1.continuous.aemeasurable hΦ.continuous.aestronglyMeasurable,
    integral_map h.initial_continuous.aemeasurable hΦ.continuous.aestronglyMeasurable]
  exact h.casimir_complex ht hΦ

/-- The moment identity holds for real orders and entails finiteness
of the integrals on both sides. -/
theorem moment (h : ClassicalSolution α f S θ u) (ht : t ∈ Icc 0 S) (hp : 0 ≤ p) :
    IntegrableOn (fun x => |θ t x| ^ p) cell ∧ IntegrableOn (fun x => |f x| ^ p) cell ∧
    mean (fun x => |θ t x| ^ p) = mean (fun x => |f x| ^ p) := by
  let Φ : ℝ → ℝ := fun y => |y| ^ p
  have hΦ : Continuous Φ := continuous_abs.rpow_const (fun _ => Or.inr hp)
  have hc := (h.slice ht).1.continuous
  refine ⟨(hΦ.comp hc).continuousOn.integrableOn_compact Gradient.cell_compact,
    (hΦ.comp h.initial_continuous).continuousOn.integrableOn_compact Gradient.cell_compact,?_⟩
  have he := congrArg (fun m => ∫ y, Φ y ∂m) (h.distribution ht)
  rw [integral_map hc.aemeasurable hΦ.aestronglyMeasurable,
    integral_map h.initial_continuous.aemeasurable hΦ.aestronglyMeasurable] at he
  exact congrArg (fun a : ℝ => ((2 * Real.pi)^2)⁻¹ * a) he

end GsqgSingular.ClassicalSolution
