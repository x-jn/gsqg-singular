/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Constant.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.Spec
public import GsqgSingular.Shift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
/-!
# Exact steady solutions of in:eq

These examples exercise the closed-solution definition, the normalization,
the two components of J, and the infinite branch of the lifespan in ou:eq.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal Real
namespace GsqgSingular.Constant

theorem lifetime_top {α : ℝ} {f : Field} (h : ∀ S : ℝ, 0 < S → ExistsThrough α f S) :
    lifetime α f = ⊤ := by
  by_contra ht
  let S := (lifetime α f).toReal + 1
  have hs : 0 < S := by unfold S; positivity
  have he : ENNReal.ofReal S ≤ lifetime α f := by
    unfold lifetime
    exact le_iSup₂_of_le S (h S hs) le_rfl
  have := ENNReal.toReal_mono ht he
  rw [ENNReal.toReal_ofReal hs.le] at this
  unfold S at this
  linarith

theorem solves_zero (α S : ℝ) (hS : 0 < S) :
    Solves α 0 S (fun _ _ => 0) (fun _ _ => 0) where
  positive := hS
  initial := rfl
  smooth := contDiff_const.contDiffOn
  velocitySmooth := contDiff_const.contDiffOn
  periodic := fun _ _ _ _ => rfl
  velocityPeriodic := fun _ _ _ _ => rfl
  law := by intro t ht k; simp [fourier]
  transport := by
    intro t ht x
    simp only [map_zero, neg_zero]
    exact hasDerivWithinAt_const _ _ _

theorem lifetime_zero (α : ℝ) : lifetime α 0 = ⊤ :=
  lifetime_top fun S hS => ⟨_, _, solves_zero α S hS⟩


/-- Constants are global solutions, for all values of the exponent. -/
theorem solves_constant (α S c : ℝ) (hS : 0 < S) :
    Solves α (fun _ => c) S (fun _ _ => c) (fun _ _ => 0) := by
  simpa only [Pi.zero_apply, zero_sub, neg_neg] using
    Shift.solves_sub_const (solves_zero α S hS) (-c)

theorem lifetime_constant (α c : ℝ) : lifetime α (fun _ => c) = ⊤ :=
  lifetime_top fun S hS => ⟨_, _, solves_constant α S c hS⟩

/-- The phase of a single real angular Fourier mode. -/
def angle (p : Mode) : Point →L[ℝ] ℝ :=
  (p.1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (p.2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem angle_apply (p : Mode) (x : Point) :
    angle p x = (p.1 : ℝ) * x.1 + (p.2 : ℝ) * x.2 := rfl

def wave (p : Mode) (x : Point) := Real.cos (angle p x)
def sine (p : Mode) (x : Point) := Real.sin (angle p x)

/-- The minus sign in the second component is forced by J and the gradient
of cosine. In particular, a wave at (1,0) moves only vertically. -/
def flow (α : ℝ) (p : Mode) (x : Point) : Point :=
  (p.2 * symbol α p * sine p x, -p.1 * symbol α p * sine p x)

theorem angle_lattice (p k : Mode) (x : Point) :
    angle p (x + lattice k) = angle p x +
      (↑(p.1 * k.1 + p.2 * k.2) : ℝ) * (2 * π) := by
  simp only [angle_apply, lattice, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

theorem periodic_wave (p : Mode) : Periodic (wave p) := by
  intro x k
  rw [wave, angle_lattice, Real.cos_add_int_mul_two_pi, wave]

theorem periodic_sine (p : Mode) : Periodic (sine p) := by
  intro x k
  rw [sine, angle_lattice, Real.sin_add_int_mul_two_pi, sine]

theorem periodic_flow (α : ℝ) (p : Mode) : Periodic (flow α p) := by
  intro x k
  simp only [flow, periodic_sine p x k]

theorem smooth_wave (p : Mode) : ContDiff ℝ ∞ (wave p) :=
  (angle p).contDiff.cos

theorem smooth_flow (α : ℝ) (p : Mode) : ContDiff ℝ ∞ (flow α p) :=
  (contDiff_const.mul (angle p).contDiff.sin).prodMk
    (contDiff_const.mul (angle p).contDiff.sin)

theorem shear (α : ℝ) (p : Mode) (x : Point) :
    fderiv ℝ (wave p) x (flow α p x) = 0 := by
  rw [show wave p = (fun y => Real.cos (angle p y)) from rfl,
      ((angle p).hasFDerivAt.cos).fderiv]
  change -Real.sin (angle p x) * angle p (flow α p x) = 0
  simp only [angle_apply, flow]
  ring

theorem phase_add (p q : Mode) (x : Point) :
    Shift.phase p x * Shift.phase q x = Shift.phase (p + q) x := by
  simp only [Shift.phase, ← Complex.exp_add, Prod.fst_add, Prod.snd_add]
  congr 1
  push_cast
  ring

theorem phase_integral (p : Mode) :
    ((2 * π) ^ 2)⁻¹ • (∫ x in cell, Shift.phase p x) =
      if p = 0 then (1 : ℂ) else 0 := by
  by_cases hp : p = 0
  · subst p
    have hv : volume.real cell = (2 * π) ^ 2 := by
      rw [measureReal_def, cell, Icc_prod_eq, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal
          (sub_nonneg.mpr (neg_le_self Real.pi_pos.le))]
      ring
    simp only [Shift.phase, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, zero_mul,
      add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, setIntegral_const, hv,
      smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 Real.two_pi_pos.ne'), one_smul, ite_true]
  · rw [ite_eq_right hp, Shift.integral_phase hp, smul_zero]

theorem two_modes (p k : Mode) (a b : ℂ) (f : Field)
    (h : ∀ x, (f x : ℂ) = a * Shift.phase (-p) x + b * Shift.phase p x) :
    fourier f k = (if k = p then a else 0) + (if k = -p then b else 0) := by
  have hi (c : ℂ) (q : Mode) : IntegrableOn (fun x => c * Shift.phase q x) cell :=
    (continuous_const.mul (Shift.continuous_phase q)).continuousOn.integrableOn_compact isCompact_Icc
  change ((2 * π) ^ 2)⁻¹ • (∫ x in cell, (f x : ℂ) * Shift.phase k x) = _
  simp_rw [h, add_mul, mul_assoc, phase_add]
  rw [integral_add (hi a (-p + k)) (hi b (p + k)), integral_const_mul,
    integral_const_mul, smul_add, ← mul_smul_comm, ← mul_smul_comm, phase_integral,
    phase_integral]
  have h₁ : -p + k = 0 ↔ k = p := by rw [add_comm, ← sub_eq_add_neg, sub_eq_zero]
  have h₂ : p + k = 0 ↔ k = -p := by rw [add_comm, eq_neg_iff_add_eq_zero]
  simp only [h₁, h₂, mul_ite, mul_one, mul_zero]

theorem phase_pos (p : Mode) (x : Point) :
    Shift.phase (-p) x = Complex.exp ((angle p x : ℂ) * Complex.I) := by
  rw [Shift.phase, angle_apply]
  congr 1
  simp only [Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

theorem phase_neg (p : Mode) (x : Point) :
    Shift.phase p x = Complex.exp (-(angle p x : ℂ) * Complex.I) := by
  rw [Shift.phase, angle_apply]
  congr 1
  ring

theorem fourier_wave (p k : Mode) :
    fourier (wave p) k = (if k = p then 1 / 2 else 0) +
      (if k = -p then 1 / 2 else 0) := by
  apply two_modes
  intro x
  rw [wave, Complex.ofReal_cos, Complex.cos, phase_pos, phase_neg]
  ring

theorem fourier_sine (p k : Mode) :
    fourier (sine p) k = (if k = p then -Complex.I / 2 else 0) +
      (if k = -p then Complex.I / 2 else 0) := by
  apply two_modes
  intro x
  rw [sine, Complex.ofReal_sin, Complex.sin, phase_pos, phase_neg]
  ring

theorem fourier_scale (a : ℝ) (f : Field) (k : Mode) :
    fourier (fun x => a * f x) k = (a : ℂ) * fourier f k := by
  simp only [fourier, Complex.ofReal_mul, mul_assoc, integral_const_mul, mul_smul_comm]

theorem symbol_neg (α : ℝ) (p : Mode) : symbol α (-p) = symbol α p := by
  simp [symbol]

theorem wave_law (α : ℝ) (p : Mode) : VelocityLaw α (wave p) (flow α p) := by
  intro k
  simp only [flow, fourier_scale, fourier_wave, fourier_sine, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_intCast]
  by_cases hp : k = p
  · subst k
    by_cases hn : p = -p
    · have hz : p = 0 := by
        have h₁ := congrArg Prod.fst hn
        have h₂ := congrArg Prod.snd hn
        simp only [Prod.fst_neg, Prod.snd_neg] at h₁ h₂
        exact Prod.ext (show p.1 = 0 by omega) (show p.2 = 0 by omega)
      simp [hz]
    · simp only [ite_true, ite_eq_right hn]
      constructor <;> ring
  · rw [ite_eq_right hp, ite_eq_right hp]
    by_cases hn : k = -p
    · subst k
      simp only [ite_true, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, symbol_neg]
      constructor <;> ring
    · simp [hn]

/-- Each integer frequency produces an exact stationary shear for every α.
This checks both the transport equation and the full set of Fourier constraints. -/
theorem solves_wave (α S : ℝ) (p : Mode) (hS : 0 < S) :
    Solves α (wave p) S (fun _ => wave p) (fun _ => flow α p) where
  positive := hS
  initial := rfl
  smooth := ((smooth_wave p).comp contDiff_snd).contDiffOn
  velocitySmooth := ((smooth_flow α p).comp contDiff_snd).contDiffOn
  periodic := fun _ _ => periodic_wave p
  velocityPeriodic := fun _ _ => periodic_flow α p
  law := fun _ _ => wave_law α p
  transport t _ x := by
    rw [shear, neg_zero]
    exact hasDerivWithinAt_const _ _ _

theorem lifetime_wave (α : ℝ) (p : Mode) : lifetime α (wave p) = ⊤ :=
  lifetime_top fun S hS => ⟨_, _, solves_wave α S p hS⟩

end GsqgSingular.Constant
