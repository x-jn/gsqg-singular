/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Spec.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# The target of the gSQG problem

This file specifies propositions. It does not assert they have proofs.
The scalar and velocity are real periodic lifts. The Fourier condition tests
all frequencies, including zero, without a convention for divergent series.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal
namespace GsqgSingular

abbrev Point := ℝ × ℝ
abbrev Mode := ℤ × ℤ
abbrev Field := Point → ℝ
abbrev Path := ℝ → Field
abbrev Velocity := ℝ → Point → Point

def lattice (k : Mode) : Point := (2 * Real.pi * k.1, 2 * Real.pi * k.2)
def cell : Set Point := Icc (-Real.pi, -Real.pi) (Real.pi, Real.pi)

def Periodic {E : Type*} (f : Point → E) : Prop :=
  ∀ x k, f (x + lattice k) = f x

def SmoothPeriodic (f : Field) : Prop := ContDiff ℝ ∞ f ∧ Periodic f

def mean (f : Field) : ℝ := ((2 * Real.pi) ^ 2)⁻¹ * ∫ x in cell, f x

def fourier (f : Field) (k : Mode) : ℂ :=
  (((2 * Real.pi) ^ 2)⁻¹ : ℝ) •
    ∫ x in cell, (f x : ℂ) * Complex.exp
      (-Complex.I * (((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2 : ℝ) : ℂ))

/-- Symbol of the scalar potential, including the convention at zero in in:eq. -/
def symbol (α : ℝ) (k : Mode) : ℝ :=
  if k = 0 then 0 else ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ (-1 + α / 2)

/-- The two real components have Fourier coefficients i Jk m(k) θ̂(k). -/
def VelocityLaw (α : ℝ) (f : Field) (v : Point → Point) : Prop :=
  ∀ k : Mode,
    fourier (fun x => (v x).1) k = -(k.2 : ℂ) * Complex.I * symbol α k * fourier f k ∧
    fourier (fun x => (v x).2) k = (k.1 : ℂ) * Complex.I * symbol α k * fourier f k

/-- Closed smooth solutions, including the one-sided time equations.
The values of the total functions off the time interval are irrelevant. -/
structure Solves (α : ℝ) (f : Field) (S : ℝ) (θ : Path) (u : Velocity) : Prop where
  positive : 0 < S
  initial : θ 0 = f
  smooth : ContDiffOn ℝ ∞ (Function.uncurry θ) (Icc 0 S ×ˢ (univ : Set Point))
  velocitySmooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 S ×ˢ (univ : Set Point))
  periodic : ∀ t ∈ Icc 0 S, Periodic (θ t)
  velocityPeriodic : ∀ t ∈ Icc 0 S, Periodic (u t)
  law : ∀ t ∈ Icc 0 S, VelocityLaw α (θ t) (u t)
  transport : ∀ t ∈ Icc 0 S, ∀ x,
    HasDerivWithinAt (fun r => θ r x) (-(fderiv ℝ (θ t) x (u t x))) (Icc 0 S) t

def ExistsThrough (α : ℝ) (f : Field) (S : ℝ) : Prop := ∃ θ u, Solves α f S θ u

/-- Supremum of the lengths of all smooth closed solutions, as in ou:eq. -/
def lifetime (α : ℝ) (f : Field) : ℝ≥0∞ :=
  ⨆ S : ℝ, ⨆ (_ : ExistsThrough α f S), ENNReal.ofReal S

/-- Includes strict extension through each regular endpoint and uniqueness
of the scalar and the associated velocity on every common interval. -/
structure Maximal (α : ℝ) (f : Field) (θ : Path) (u : Velocity) : Prop where
  positive : 0 < lifetime α f
  solves : ∀ S : ℝ, 0 < S → ENNReal.ofReal S < lifetime α f → Solves α f S θ u
  extendible : ∀ S : ℝ, ExistsThrough α f S → ENNReal.ofReal S < lifetime α f
  unique : ∀ S ψ v, Solves α f S ψ v →
    EqOn ψ θ (Icc 0 S) ∧ EqOn v u (Icc 0 S)

/-- Extended positive Wiener seminorm with weight |k|^α for k ≠ 0. -/
def wiener (α : ℝ) (f : Field) : ℝ≥0∞ :=
  ∑' k : Mode, ENNReal.ofReal
    (if k = 0 then 0 else ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ (α / 2) * ‖fourier f k‖)

def Diverges (α : ℝ) (θ : Path) (T : ℝ) : Prop :=
  (∫⁻ t in Ico 0 T, wiener α (θ t)) = ⊤

def LocalTheory (α : ℝ) : Prop :=
  ∀ f, SmoothPeriodic f → ∃ θ u, Maximal α f θ u ∧
    ∀ T : ℝ, lifetime α f = ENNReal.ofReal T → Diverges α θ T

structure Datum (f : Field) : Prop where
  regular : SmoothPeriodic f
  mean_zero : mean f = 0

def BlowupAt (α T : ℝ) (f : Field) : Prop :=
  Datum f ∧ 0 < T ∧ lifetime α f = ENNReal.ofReal T ∧
    ∃ θ u, Maximal α f θ u ∧ Diverges α θ T

def AtExponent (α : ℝ) : Prop := ∃ (f : Field) (T : ℝ), BlowupAt α T f
def FirstExponent : Prop := ∃ α : ℝ, 1 < α ∧ α < 2 ∧ AtExponent α
def MainStatement : Prop := ∀ α : ℝ, 1 < α → α < 2 → AtExponent α
def PrescribedStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 2 → ∀ T : ℝ, 0 < T → ∃ f : Field, BlowupAt α T f

/-- Lebesgue integrability on a period cell, including both velocity components. -/
def FiniteEnergy (θ : Path) (u : Velocity) (t : ℝ) : Prop :=
  IntegrableOn (fun x => θ t x ^ 2) cell ∧
  IntegrableOn (fun x => (u t x).1 ^ 2 + (u t x).2 ^ 2) cell

end GsqgSingular
