/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Banach

@[expose] public section

/-!
# Lebesgue inputs and atoms in the path norm

Assembly uses the discrete coefficient at every integer. It is additive
on the mass and on synthesis, including the derivative paths, and
preserves finite mass precisely under summability of the atomic norms.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Horizontal
open VerticalJet StarProduct Mixed

section Assembly

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {f : ℝ → X} {a : ℤ → X}

/-- Synthesis of the mixed density includes the full Fourier series of
the atoms and the continuous transform of the Lebesgue part. -/
theorem synth_assemble (hf : Integrable f) (ha : Summable (fun n => ‖a n‖)) (x : ℝ) :
    synth mixed (assemble f a) x = synth volume f x +
      ∑' n : ℤ, Complex.exp (↑((n:ℝ)*x) * Complex.I) • a n := by
  have hi := Push.integrable_phase (S := fun k => k)
    (integrable_assemble_iff.mpr ⟨hf, ha⟩) measurable_id x
  unfold synth
  rw [integral_mixed hi]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [assemble_ae f a] with k hk
    rw [hk]
  · simp only [assemble_int]

theorem synth_ofDensity (hf : Integrable f) (x : ℝ) :
    synth mixed (ofDensity f) x = synth volume f x := by
  simpa [ofDensity] using synth_assemble (a := 0) hf (by simp) x

end Assembly

namespace Weights

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] {E : Set ℝ} [CompactSpace E]
    {m : ℕ} {W : Weights T} {f : ℝ → C(T, Jet E m)} {a : ℤ → C(T, Jet E m)}

@[simp] theorem envelope_zero (W : Weights T) (k : ℝ) :
    W.envelope k (0 : C(T, Jet E m)) = 0 := by simp [envelope]

theorem mass_first (W : Weights T) (N : ℕ) (hN : 0 < N) (f : ℝ → C(T, Jet E m)) :
    W.mass (first N hN) f =
      ∑' n : ℤ, ENNReal.ofReal (W.envelope (n / (N : ℝ)) (f (n / (N : ℝ)))) := by
  simp [mass, first, atoms, firstGrid, lintegral_sum_measure]

theorem mass_assemble (W : Weights T) (f : ℝ → C(T, Jet E m)) (a : ℤ → C(T, Jet E m)) :
    W.mass mixed (assemble f a) =
      W.mass volume f + ∑' n : ℤ, ENNReal.ofReal (W.envelope n (a n)) := by
  unfold mass
  rw [lintegral_mixed]
  simp only [assemble_int]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [assemble_ae f a] with k hk
  rw [hk]

@[simp] theorem mass_ofDensity (W : Weights T) (f : ℝ → C(T, Jet E m)) :
    W.mass mixed (ofDensity f) = W.mass volume f := by simp [ofDensity, mass_assemble]

theorem finite_assemble_iff :
    W.Finite mixed (assemble f a) ↔
      W.Finite volume f ∧ Summable (fun n : ℤ => W.envelope n (a n)) := by
  have he : (fun k => W.envelope k (assemble f a k)) =ᵐ[volume]
      (fun k => W.envelope k (f k)) :=
    (assemble_ae f a).mono fun k hk => congrArg (W.envelope k) hk
  have hnorm (n : ℤ) : ‖W.envelope n (assemble f a n)‖ = W.envelope n (a n) := by
    rw [assemble_int, Real.norm_of_nonneg (W.envelope_nonneg _ _)]
  constructor
  · intro h
    have hf := (integrable_assemble_iff.mp h.integrable).1
    obtain ⟨hv,ha⟩ := integrable_mixed_iff.mp h.envelope
    exact ⟨(finite_iff hf.1).mpr (hv.congr he), ha.congr hnorm⟩
  · rintro ⟨hf,ha⟩
    have hs : Summable (fun n => ‖a n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => W.norm_le_envelope n (a n)) (ha.mul_left W.bound)
    have hi := integrable_assemble_iff.mpr ⟨hf.integrable, hs⟩
    exact (finite_iff hi.1).mpr (integrable_mixed_iff.mpr
      ⟨hf.envelope.congr he.symm, ha.congr fun n => (hnorm n).symm⟩)

@[simp] theorem finite_ofDensity_iff :
    W.Finite mixed (ofDensity f) ↔ W.Finite volume f := by
  simp [ofDensity, finite_assemble_iff]

/-- Embedding the Lebesgue space preserves the norm exactly. -/
theorem ofDensity_space (u : W.Space volume E m) :
    ∃ v : W.Space mixed E m, (∀ n : ℤ, coeff v n = 0) ∧
      (∀ x, synth mixed (coeff v) x = synth volume (coeff u) x) ∧ ‖v‖ = ‖u‖ := by
  have hf := finite_coeff u
  have hv := finite_ofDensity_iff.mpr hf
  refine ⟨hv.toSpace, ?_, ?_, ?_⟩
  · intro n
    exact ((ae_mixed_iff.mp (coeff_toSpace hv)).2 n).trans (ofDensity_int _ n)
  · intro x
    refine Eq.trans ?_ (synth_ofDensity hf.integrable x)
    refine integral_congr_ae ?_
    filter_upwards [coeff_toSpace hv] with k hk
    rw [hk]
  · have he := norm_toSpace hv
    rw [mass_ofDensity, mass_coeff] at he
    exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _)).mp he

end Weights
end GsqgSingular.Horizontal
