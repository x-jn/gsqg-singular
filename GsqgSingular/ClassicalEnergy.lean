/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Gradient.lean,
   Gsqg/Lifetime.lean and Gsqg/EnergyUnique.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.Stability
public import GsqgSingular.ClassicalSpec

@[expose] public section

/-! # Differentiation of the distance to a classical competitor -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace GsqgSingular.ClassicalSolution

open EnergyUnique
variable {α S t s : ℝ} {f g : Field} {θ ψ : Path} {u v : Velocity}
set_option maxHeartbeats 700000

theorem of_smooth (h : Solves α f S θ u) : ClassicalSolution α f S θ u :=
  ⟨h.positive,h.initial,h.smooth.of_le (by simp),h.velocitySmooth.continuousOn,
    h.periodic,h.velocityPeriodic,h.law,h.transport⟩

theorem velocity_slice (h : ClassicalSolution α f S θ u) (ht : t ∈ Icc 0 S) :
    Continuous (u t) :=
  h.continuous.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht,trivial⟩)

theorem slice (h : ClassicalSolution α f S θ u) (hs : s ∈ Icc 0 S) :
    ContDiff ℝ 1 (θ s) ∧ Periodic (θ s) := by
  refine ⟨?_, h.periodic s hs⟩
  exact h.regular.comp_contDiff
    ((contDiff_const (c := s)).prodMk contDiff_id) (fun _ => ⟨hs, trivial⟩)

/-- Restriction preserves the one-sided transport equation at the new endpoint. -/
theorem restrict (h : ClassicalSolution α f S θ u) (hs : 0 < s) (hsS : s ≤ S) :
    ClassicalSolution α f s θ u := by
  have hi : Icc 0 s ⊆ Icc 0 S := Icc_subset_Icc_right hsS
  exact ⟨hs, h.initial,
    h.regular.mono (prod_mono_left hi), h.continuous.mono (prod_mono_left hi),
    fun t ht => h.periodic t (hi ht), fun t ht => h.velocityPeriodic t (hi ht),
    fun t ht => h.law t (hi ht), fun t ht x => (h.transport t (hi ht) x).mono hi⟩

theorem continuousOn_spatial (s : Set ℝ)
    (h : ContDiffOn ℝ 1 (Function.uncurry θ) (s ×ˢ (univ : Set Point))) :
    ContinuousOn (fun p : ℝ × Point => fderiv ℝ (θ p.1) p.2)
      (s ×ˢ (univ : Set Point)) := by
  let A := s ×ˢ (univ : Set Point)
  have hc : ContDiffOn ℝ 1 (Function.uncurry fun p : ℝ × Point => θ p.1)
      (A ×ˢ (univ : Set Point)) :=
    h.comp ((contDiffOn_fst.fst).prodMk contDiffOn_snd) (fun _ hx => ⟨hx.1.1, hx.2⟩)
  intro x hx
  have hd := ContDiffWithinAt.fderivWithin (m := 0)
    (f := fun p : ℝ × Point => θ p.1) (g := Prod.snd)
    (hc (x, x.2) ⟨hx, trivial⟩) contDiffWithinAt_snd uniqueDiffOn_univ
    (by simp) hx (by simp)
  simpa only [fderivWithin_univ] using hd.continuousWithinAt

theorem energy_continuous (h : ClassicalSolution α f S θ u) (k : ClassicalSolution α g S ψ v) :
    ContinuousOn (fun t => energy (θ t) (ψ t)) (Icc 0 S) := by
  refine continuous_integral (F := fun t x => (θ t x - ψ t x)^2) ?_
  exact ((h.regular.continuousOn.sub k.regular.continuousOn).pow 2).mono
    (prod_mono_right (subset_univ _))

theorem density_continuous (h : ClassicalSolution α f S θ u) (k : ClassicalSolution α g S ψ v) :
    ContinuousOn (Function.uncurry (density θ ψ u v)) (Icc 0 S ×ˢ cell) := by
  have h₁ := (continuousOn_spatial _ h.regular).clm_apply h.continuous
  have h₂ := (continuousOn_spatial _ k.regular).clm_apply k.continuous
  exact (((continuousOn_const (c := (2 : ℝ))).mul
    (h.regular.continuousOn.sub k.regular.continuousOn)).mul
      (h₁.neg.add h₂)).mono (prod_mono_right (subset_univ _))

theorem energy_derivative (h : ClassicalSolution α f S θ u) (k : ClassicalSolution α g S ψ v)
    (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun r => energy (θ r) (ψ r)) (∫ x in cell, density θ ψ u v t x) t := by
  refine deriv_integral (F := fun t x => (θ t x - ψ t x)^2)
    (((h.regular.continuousOn.sub k.regular.continuousOn).pow 2).mono
      (prod_mono_right (subset_univ _))) (density_continuous h k) ?_ ht
  intro s hs x _
  have h1 := (h.transport s (Ioo_subset_Icc_self hs) x).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have h2 := (k.transport s (Ioo_subset_Icc_self hs) x).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  exact ((h1.sub h2).pow 2).congr_deriv (by simp [density, sub_eq_add_neg])

theorem eq_of_energy_zero (hf : ContDiff ℝ 1 f ∧ Periodic f) (hg : ContDiff ℝ 1 g ∧ Periodic g) (h : energy f g = 0) :
    f = g := by
  have hc : Continuous (fun x => (f x - g x)^2) := (hf.1.continuous.sub hg.1.continuous).pow 2
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (hc.continuousOn.integrableOn_compact Gradient.cell_compact)).mp h
  have heq := Measure.eqOn_of_ae_eq hae hc.continuousOn continuousOn_const
    Gradient.cell_closure_interior.symm.subset
  funext x
  obtain ⟨y, hy, k, rfl⟩ := Quotient.exists_cell x
  rw [hf.2 y k, hg.2 y k]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (heq hy))

end GsqgSingular.ClassicalSolution
