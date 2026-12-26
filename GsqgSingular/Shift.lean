/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Shift.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.Spec
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Invariance under subtraction of a constant

At the end of the proof of `ou:main`, the same datum is centered.
The argument works for any real constant. It uses the actual Fourier law in
in:eq and transports all closed solutions in both directions.
-/

noncomputable section

open MeasureTheory Set
open scoped Real ENNReal

namespace GsqgSingular.Shift

/-- Orthogonality on the full period in the angular variable. -/
theorem integral_phase_coord {n : ℤ} (hn : n ≠ 0) :
    ∫ x in Icc (-π) π, Complex.exp ((-Complex.I * n) * (x : ℂ)) = 0 := by
  have hc : -Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Int.cast_ne_zero.mpr hn)
  have h : Complex.exp ((-Complex.I * n) * (π : ℂ)) =
      Complex.exp ((-Complex.I * n) * ((-π : ℝ) : ℂ)) := by
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    exact ⟨-n, by push_cast; ring⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (neg_le_self Real.pi_pos.le), integral_exp_mul_complex hc, h, sub_self, zero_div]

/-- The angular Fourier character with the sign used in the specification. -/
def phase (k : Mode) (x : Point) : ℂ :=
  Complex.exp (-Complex.I * (((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2 : ℝ) : ℂ))

theorem continuous_phase (k : Mode) : Continuous (phase k) := by unfold phase; fun_prop

theorem integral_phase {k : Mode} (hk : k ≠ 0) : ∫ x in cell, phase k x = 0 := by
  have hphase : phase k = fun x : Point =>
      Complex.exp ((-Complex.I * k.1) * (x.1 : ℂ)) *
      Complex.exp ((-Complex.I * k.2) * (x.2 : ℂ)) := by
    funext x
    rw [phase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hphase, cell, Icc_prod_eq, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x : ℝ => Complex.exp ((-Complex.I * k.1) * (x : ℂ)))
      (fun y : ℝ => Complex.exp ((-Complex.I * k.2) * (y : ℂ)))]
  by_cases h : k.1 = 0
  · have h₂ : k.2 ≠ 0 := fun he => hk (Prod.ext h he)
    rw [integral_phase_coord h₂, mul_zero]
  · rw [integral_phase_coord h, zero_mul]

theorem fourier_sub_const {f : Field} (hf : Continuous f) (c : ℝ)
    {k : Mode} (hk : k ≠ 0) : fourier (fun x => f x - c) k = fourier f k := by
  have h₁ : IntegrableOn (fun x => (f x : ℂ) * phase k x) cell :=
    ((Complex.continuous_ofReal.comp hf).mul (continuous_phase k)).continuousOn.integrableOn_compact
      isCompact_Icc
  have h₂ : IntegrableOn (fun x => (c : ℂ) * phase k x) cell :=
    ((continuous_const (y := (c : ℂ))).mul (continuous_phase k)).continuousOn.integrableOn_compact isCompact_Icc
  unfold fourier
  change _ • (∫ x in cell, ((f x - c : ℝ) : ℂ) * phase k x) =
    _ • (∫ x in cell, (f x : ℂ) * phase k x)
  simp_rw [Complex.ofReal_sub, sub_mul]
  rw [integral_sub h₁ h₂, integral_const_mul, integral_phase hk, mul_zero, sub_zero]

theorem velocity_sub_const {f : Field} {v : Point → Point} {α : ℝ}
    (hf : Continuous f) (h : VelocityLaw α f v) (c : ℝ) :
    VelocityLaw α (fun x => f x - c) v := by
  intro k
  by_cases hk : k = 0
  · simpa [hk] using h k
  · rw [fourier_sub_const hf c hk]
    exact h k

variable {α S T : ℝ} {f : Field} {θ : Path} {u : Velocity}

/-- No regularity assumption outside the closed interval. -/
theorem solves_sub_const (h : Solves α f S θ u) (c : ℝ) :
    Solves α (fun x => f x - c) S (fun t x => θ t x - c) u where
  positive := h.positive
  initial := by simp only [h.initial]
  smooth := h.smooth.sub contDiffOn_const
  velocitySmooth := h.velocitySmooth
  periodic t ht x k := by simp only [h.periodic t ht x k]
  velocityPeriodic := h.velocityPeriodic
  law t ht := by
    have ht' : Continuous (θ t) :=
      h.smooth.continuousOn.comp_continuous
        (f := fun x : Point => (t, x)) (continuous_const.prodMk continuous_id)
        (fun x => ⟨ht, mem_univ x⟩)
    exact velocity_sub_const ht' (h.law t ht) c
  transport t ht x := by
    rw [fderiv_sub_const]
    exact (h.transport t ht x).sub_const c

theorem existsThrough_sub_const (α : ℝ) (f : Field) (S c : ℝ) :
    ExistsThrough α (fun x => f x - c) S ↔ ExistsThrough α f S := by
  constructor
  · rintro ⟨ψ, v, h⟩
    refine ⟨fun t x => ψ t x - -c, v, ?_⟩
    simpa only [sub_neg_eq_add, sub_add_cancel] using solves_sub_const h (-c)
  · rintro ⟨ψ, v, h⟩
    exact ⟨_, v, solves_sub_const h c⟩

theorem lifetime_sub_const (α : ℝ) (f : Field) (c : ℝ) :
    lifetime α (fun x => f x - c) = lifetime α f := by
  simp_rw [lifetime, existsThrough_sub_const α f _ c]

/-- The mean of the original datum is subtracted once for all times. -/
theorem lifetime_centered (α : ℝ) (f : Field) :
    lifetime α (fun x => f x - mean f) = lifetime α f :=
  lifetime_sub_const α f (mean f)

theorem maximal_sub_const (h : Maximal α f θ u) (c : ℝ) :
    Maximal α (fun x => f x - c) (fun t x => θ t x - c) u where
  positive := by rw [lifetime_sub_const]; exact h.positive
  solves R hR hlt := by
    rw [lifetime_sub_const] at hlt
    exact solves_sub_const (h.solves R hR hlt) c
  extendible R he := by
    rw [lifetime_sub_const]
    exact h.extendible R ((existsThrough_sub_const α f R c).mp he)
  unique R ψ v hψ := by
    have hback : Solves α f R (fun t x => ψ t x - -c) v := by
      simpa only [sub_neg_eq_add, sub_add_cancel] using solves_sub_const hψ (-c)
    obtain ⟨hθ, hu⟩ := h.unique _ _ _ hback
    refine ⟨fun t ht => ?_, hu⟩
    funext x
    have hx : ψ t x - -c = θ t x := congrFun (hθ ht) x
    simp only [← hx, sub_neg_eq_add, add_sub_cancel_right]

end GsqgSingular.Shift
