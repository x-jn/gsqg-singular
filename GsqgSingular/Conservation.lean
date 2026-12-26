module

public import GsqgSingular.Hamiltonian

@[expose] public section

/-! # Scalar invariants and finite kinetic energy for the actual equation -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace GsqgSingular
open UniformDecay EnergyUnique

variable {α S t : ℝ} {f : Field} {θ : Path} {u : Velocity}

/-- The Euclidean square integrals exist at both time faces as well. -/
theorem Solves.finite_energy (h : Solves α f S θ u) (ht : t ∈ Icc 0 S) :
    FiniteEnergy θ u t := by
  have hc := (velocity_slice h ht).continuous
  exact ⟨(((Lifetime.slice h ht).1.continuous).pow 2).continuousOn.integrableOn_compact
    Gradient.cell_compact, ((hc.fst.pow 2).add (hc.snd.pow 2)).continuousOn.integrableOn_compact
      Gradient.cell_compact⟩

private theorem observe (h : Solves α f S θ u) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    Regular S (fun r => F ∘ θ r) :=
  ⟨h.positive, hF.comp_contDiffOn h.smooth, by
    intro r hr x k
    exact congrArg F (h.periodic r hr x k)⟩

private theorem observable_derivative (h : Solves α f S θ u) {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun r => ∫ x in cell, F (θ r x)) 0 t := by
  let b : Path := fun r => F ∘ θ r
  have hb : Regular S b := observe h hF
  have hd : ∀ s ∈ Ioo 0 S, ∀ x ∈ cell,
      HasDerivAt (fun r => b r x) (time S b s x) s := by
    intro s hs x _
    exact (hb.time_deriv (Ioo_subset_Icc_self hs) x).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have he := Ioo_subset_Icc_self ht
  apply (deriv_integral (F := b) (D := time S b)
    (hb.smooth.continuousOn.mono (prod_mono_right (subset_univ _)))
    (hb.time_reg.smooth.continuousOn.mono (prod_mono_right (subset_univ _))) hd ht).congr_deriv
  have hz := Hamiltonian.integral_transport (hb.slice he) (velocity_slice h he)
    (h.velocityPeriodic t he) (FourierDeriv.solution_divergence_free h he)
  rw [← neg_zero, ← hz, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  have hθ := (h.transport t he x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have h₁ := (hF.differentiable (by simp) (θ t x)).hasFDerivAt.comp_hasDerivAt t hθ
  have h₂ := (hb.time_deriv he x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  change time S b t x = -(fderiv ℝ (F ∘ θ t) x (u t x))
  rw [fderiv_comp x (hF.differentiable (by simp) _) ((Lifetime.slice h he).1.differentiable (by simp) x)]
  simpa only [ContinuousLinearMap.comp_apply, map_neg] using h₂.unique h₁

/-- All smooth scalar observables are conserved by the actual velocity. -/
theorem Solves.observable (h : Solves α f S θ u) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (ht : t ∈ Icc 0 S) : mean (F ∘ θ t) = mean (F ∘ f) := by
  rcases ht.1.eq_or_lt with he | hp
  · rw [← he, h.initial]
  let E := fun s => ∫ x in cell, F (θ s x)
  have hc : ContinuousOn E (Icc 0 S) :=
    continuous_integral (F := fun s => F ∘ θ s)
      ((observe h hF).smooth.continuousOn.mono (prod_mono_right (subset_univ _)))
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope E (fun _ => 0) hp
    (hc.mono (Icc_subset_Icc_right ht.2))
    (fun _ hr => observable_derivative h hF ⟨hr.1, hr.2.trans_le ht.2⟩)
  have heq : E t = E 0 :=
    sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hp.ne'))
  unfold E at heq
  rw [h.initial] at heq
  exact congrArg (((2 * Real.pi) ^ 2)⁻¹ * ·) heq

theorem Solves.mean_eq (h : Solves α f S θ u) (ht : t ∈ Icc 0 S) :
    mean (θ t) = mean f := h.observable contDiff_id ht

theorem Solves.l2_eq (h : Solves α f S θ u) (ht : t ∈ Icc 0 S) :
    mean (fun x => θ t x ^ 2) = mean (fun x => f x ^ 2) :=
  h.observable (F := fun y => y ^ 2) (contDiff_id.pow 2) ht

theorem Maximal.invariants (hα : α ≤ 2) (h : Maximal α f θ u) (ht : 0 ≤ t)
    (he : ENNReal.ofReal t < lifetime α f) :
    FiniteEnergy θ u t ∧ mean (θ t) = mean f ∧
    mean (fun x => θ t x ^ 2) = mean (fun x => f x ^ 2) ∧
    hamiltonian α (θ t) = hamiltonian α f := by
  obtain ⟨b, htb, hb⟩ := Lifetime.lt_lifetime_iff.mp he
  have hs := h.solves b (ht.trans_lt htb) (h.extendible b hb)
  have hh : t ∈ Icc 0 b := ⟨ht, htb.le⟩
  exact ⟨hs.finite_energy hh, hs.mean_eq hh, hs.l2_eq hh, Hamiltonian.conserved hα hs hh⟩

end GsqgSingular
