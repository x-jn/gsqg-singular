module

public import GsqgSingular.TriadDefs
public import GsqgSingular.Velocity
public import GsqgSingular.UniformDecay
public import Mathlib.Data.Int.Interval

@[expose] public section

/-! # Symmetric rectangular Galerkin projections on the angular torus -/
noncomputable section
open Set
namespace GsqgSingular.Galerkin

abbrev Coeff := Mode → ℂ
abbrev Orbit := ℝ → Coeff

def box (N : ℕ) : Finset Mode :=
  Finset.product (Finset.Icc (-(N : ℤ)) N) (Finset.Icc (-(N : ℤ)) N)

def project (N : ℕ) (a : Coeff) : Coeff := fun k => if k ∈ box N then a k else 0

def Supported (N : ℕ) (a : Coeff) : Prop := ∀ k, k ∉ box N → a k = 0

def Rapid (S : ℝ) (a : Orbit) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, ∀ t ∈ Icc 0 S, ∀ k : Mode, Decay.weight k ^ m * ‖a t k‖ ≤ C

def ODE (α S : ℝ) (a : Orbit) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ k : Mode, HasDerivWithinAt (fun r => a r k)
    (rhs α (a t) (a t) k) (Icc 0 S) t

structure Truncated (α S : ℝ) (N : ℕ) (a₀ : Coeff) (a : Orbit) : Prop where
  initial : a 0 = project N a₀
  supported : ∀ t ∈ Icc 0 S, Supported N (a t)
  symm : ∀ t ∈ Icc 0 S, Synthesis.Symmetric (a t)
  deriv : ∀ t ∈ Icc 0 S, ∀ k : Mode, HasDerivWithinAt (fun r => a r k)
    (project N (rhs α (a t) (a t)) k) (Icc 0 S) t

def Bounds (S : ℝ) (a : ℕ → Orbit) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, ∀ N : ℕ, ∀ t ∈ Icc 0 S, hsEnergy m (a N t) ≤ C

def UniformSeries (S : ℝ) (a : Orbit) : Prop :=
  ∀ m : ℕ, ∃ B : Mode → ℝ, Summable B ∧ ∀ k, ∀ t ∈ Icc 0 S,
    Decay.weight k ^ m * ‖a t k‖ ≤ B k

def energyRate (α : ℝ) (m : ℕ) (a : Coeff) : ℝ :=
  ∑' k, 2 * hsWeight m k * (star (a k) * rhs α a a k).re

def control (α : ℝ) (a : Coeff) : ℝ := ∑' k, freq k ^ α * ‖a k‖

end GsqgSingular.Galerkin
