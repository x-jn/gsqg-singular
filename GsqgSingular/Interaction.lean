module

public import GsqgSingular.TriadDefs
public import GsqgSingular.Velocity
public import GsqgSingular.UniformDecay
public import GsqgSingular.EnergyUnique
public import GsqgSingular.JointSmooth

@[expose] public section

/-!
# The Fourier interaction of the actual periodic transport law

Only one factor needs a summable Fourier series in the product identity.
In the transport law the first factor is a component of velocity. Its
regularity on the cell supplies absolute convergence, without treating
the velocity as a bounded Fourier multiplier on scalar L².
-/

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff
namespace GsqgSingular

namespace Interaction
open Synthesis

variable {f g : Field} {v : Point → Point} {α : ℝ}

/-- Fourier convolution at a fixed frequency. One factor is reconstructed by
absolute convergence. For the other, continuity suffices. -/
theorem product_hasSum (hf : SmoothPeriodic f) (hg : Continuous g) (k : Mode) :
    HasSum (fun p => fourier f p * fourier g (k - p))
      (fourier (fun x => f x * g x) k) := by
  let F := fun (p : Mode) (x : Point) => fourier f p * ((g x : ℂ) * Shift.phase (k - p) x)
  have hi (p : Mode) : IntegrableOn (F p) cell :=
    (continuous_const.mul ((Complex.continuous_ofReal.comp hg).mul
      (Shift.continuous_phase _))).continuousOn.integrableOn_compact isCompact_Icc
  have hnorm (p : Mode) (x : Point) : ‖F p x‖ = ‖fourier f p‖ * ‖g x‖ := by
    simp [F, Shift.phase, Complex.norm_exp]
  have hsum : Summable fun p => ∫ x in cell, ‖F p x‖ := by
    simp_rw [hnorm, integral_const_mul]
    exact (moments hf).summable.mul_right _
  have hterm (p : Mode) (x : Point) :
      F p x = fourier f p * basis p x * ((g x : ℂ) * Shift.phase k x) := by
    have he : Shift.phase (k - p) x = basis p x * Shift.phase k x := by
      rw [basis_eq, Constant.phase_add, sub_eq_add_neg, add_comm]
    unfold F
    rw [he]
    ring
  have he (x : Point) : (∑' p, F p x) = ((f x * g x : ℝ) : ℂ) * Shift.phase k x := by
    simp_rw [hterm, tsum_mul_right]
    change series (fourier f) x * _ = _
    rw [← realSeries_eq (fourier_symmetric _), inversion hf, Complex.ofReal_mul, mul_assoc]
  have h := (hasSum_integral_of_summable_integral_norm hi hsum).const_smul
    (((2 * π)^2)⁻¹ : ℝ)
  simp_rw [he] at h
  refine h.congr_fun ?_
  intro p
  change fourier f p * (((2 * π)^2)⁻¹ • (∫ x in cell, (g x : ℂ) * Shift.phase (k - p) x)) = _
  rw [mul_smul_comm, ← integral_const_mul]

/-- Absolute convergence of the convolution, independently of any convention
for a non-summable infinite sum. -/
theorem product_summable (hf : SmoothPeriodic f) (hg : Continuous g) (k : Mode) :
    Summable fun p => ‖fourier f p * fourier g (k - p)‖ :=
  (product_hasSum hf hg k).summable.norm

theorem fourier_neg (f : Field) (k : Mode) :
    fourier (fun x => -f x) k = -fourier f k := by
  simp only [fourier, Complex.ofReal_neg, neg_mul, integral_neg, smul_neg]

/-- The sign is positive in the interaction coefficient of negative advection.
The velocity may be any smooth representative of the prescribed law. -/
theorem transport_hasSum (hg : SmoothPeriodic g) (hv : ContDiff ℝ ∞ v)
    (hp : Periodic v) (hl : VelocityLaw α f v) (k : Mode) :
    HasSum (fun p => rhsTerm α (fourier f) (fourier g) p (k - p))
      (fourier (fun x => -(fderiv ℝ g x (v x))) k) := by
  have h₁ : SmoothPeriodic (fun x => (v x).1) :=
    ⟨hv.fst, fun x n => congrArg Prod.fst (hp x n)⟩
  have h₂ : SmoothPeriodic (fun x => (v x).2) :=
    ⟨hv.snd, fun x n => congrArg Prod.snd (hp x n)⟩
  have d₁ := (Decay.smooth_periodic_deriv hg (1,0)).1.continuous
  have d₂ := (Decay.smooth_periodic_deriv hg (0,1)).1.continuous
  have hc : ContDiff ℝ 1 g := hg.1.of_le (by simp)
  simp_rw [fun x => EnergyUnique.gradient_components (fderiv ℝ g x) (v x)]
  rw [fourier_neg, FourierDeriv.fourier_add
    (f := fun x => (v x).1 * fderiv ℝ g x (1,0))
    (g := fun x => (v x).2 * fderiv ℝ g x (0,1))
    (h₁.1.continuous.mul d₁) (h₂.1.continuous.mul d₂)]
  refine ((product_hasSum h₁ d₁ k).add (product_hasSum h₂ d₂ k)).neg.congr_fun ?_
  intro p
  rw [(hl p).1, (hl p).2, FourierDeriv.fourier_fst hc hg.2, FourierDeriv.fourier_snd hc hg.2]
  unfold rhsTerm wedge
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem transport_summable (hg : SmoothPeriodic g) (hv : ContDiff ℝ ∞ v)
    (hp : Periodic v) (hl : VelocityLaw α f v) (k : Mode) :
    Summable fun p => ‖rhsTerm α (fourier f) (fourier g) p (k - p)‖ :=
  (transport_hasSum hg hv hp hl k).summable.norm

theorem fourier_transport (hg : SmoothPeriodic g) (hv : ContDiff ℝ ∞ v)
    (hp : Periodic v) (hl : VelocityLaw α f v) (k : Mode) :
    fourier (fun x => -(fderiv ℝ g x (v x))) k = rhs α (fourier f) (fourier g) k :=
  (transport_hasSum hg hv hp hl k).tsum_eq.symm

end Interaction

open UniformDecay

variable {α S t : ℝ} {f : Field} {θ : Path} {u : Velocity}

/-- The coefficient system, with one-sided derivatives at both time faces. -/
theorem Solves.coeff_ode (h : Solves α f S θ u) (ht : t ∈ Icc 0 S) (k : Mode) :
    HasDerivWithinAt (fun r => fourier (θ r) k)
      (rhs α (fourier (θ t)) (fourier (θ t)) k) (Icc 0 S) t := by
  have hθ : Regular S θ := ⟨h.positive, h.smooth, h.periodic⟩
  have hu : ContDiff ℝ ∞ (u t) := h.velocitySmooth.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht, trivial⟩)
  have he : time S θ t = fun x => -(fderiv ℝ (θ t) x (u t x)) :=
    funext fun x => (h.transport t ht x).derivWithin (uniqueDiffOn_Icc h.positive _ ht)
  rw [← Interaction.fourier_transport (hθ.slice ht) hu (h.velocityPeriodic t ht) (h.law t ht), ← he]
  exact hθ.coeff_deriv k ht

/-- Conversely, equality at every integer pair determines the real transport
law under the regularity and constitutive conditions of the specification. -/
theorem Interaction.solves_of_coeff_ode (hθ : Regular S θ) (hi : θ 0 = f)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 S ×ˢ (univ : Set Point)))
    (hp : ∀ t ∈ Icc 0 S, Periodic (u t)) (hl : ∀ t ∈ Icc 0 S, VelocityLaw α (θ t) (u t))
    (hode : ∀ t ∈ Icc 0 S, ∀ k : Mode, HasDerivWithinAt (fun r => fourier (θ r) k)
      (rhs α (fourier (θ t)) (fourier (θ t)) k) (Icc 0 S) t) :
    Solves α f S θ u := by
  refine ⟨hθ.positive, hi, hθ.smooth, hu, hθ.periodic, hp, hl, ?_⟩
  intro t ht x
  have hv : ContDiff ℝ ∞ (u t) := hu.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht, trivial⟩)
  have hf := hθ.slice ht
  have hd := hθ.time_reg.slice ht
  have he : time S θ t = fun y => -(fderiv ℝ (θ t) y (u t y)) := by
    refine FourierUnique.fourier_injective hd.1.continuous
      (((hf.1.continuous_fderiv (by simp)).clm_apply hv.continuous).neg) hd.2 ?_ ?_
    · intro y p
      dsimp only
      rw [Quotient.periodic_fderiv hf.2, hp t ht]
    · intro k
      rw [Interaction.fourier_transport hf hv (hp t ht) (hl t ht)]
      have huniq := uniqueDiffOn_Icc hθ.positive _ ht
      exact ((hθ.coeff_deriv k ht).derivWithin huniq).symm.trans
        ((hode t ht k).derivWithin huniq)
  rw [← congrFun he x]
  exact hθ.time_deriv ht x

/-- On the entire range α ≤ 2, joint regularity follows by taking one spatial
derivative of the regular stream function. -/
theorem Interaction.velocity_smooth (hα : α ≤ 2) (hθ : Regular S θ) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t => Synthesis.velocity α (θ t)))
      (Icc 0 S ×ˢ (univ : Set Point)) := by
  have hs := JointSmooth.potential_regular hα hθ
  refine ((hs.spatial_reg (0,1)).smooth.neg.prodMk (hs.spatial_reg (1,0)).smooth).congr ?_
  intro p hp
  exact congrFun (Synthesis.velocity_as_potential hα (hθ.slice hp.1)) p.2

/-- The original problem is equivalent to the coefficient ODE on regular
periodic scalar paths. The reverse implication constructs the velocity. -/
theorem Interaction.solves_iff_coeff_ode (hα : α ≤ 2) :
    (∃ u, Solves α f S θ u) ↔ Regular S θ ∧ θ 0 = f ∧
      ∀ t ∈ Icc 0 S, ∀ k : Mode, HasDerivWithinAt (fun r => fourier (θ r) k)
        (rhs α (fourier (θ t)) (fourier (θ t)) k) (Icc 0 S) t := by
  constructor
  · rintro ⟨u, h⟩
    exact ⟨⟨h.positive, h.smooth, h.periodic⟩, h.initial, fun _ ht => h.coeff_ode ht⟩
  · rintro ⟨hθ, hi, hode⟩
    exact ⟨_, solves_of_coeff_ode hθ hi (velocity_smooth hα hθ)
      (fun _ _ => Synthesis.velocity_periodic _ _)
      (fun _ ht => Synthesis.velocity_law hα (hθ.slice ht)) hode⟩

end GsqgSingular
