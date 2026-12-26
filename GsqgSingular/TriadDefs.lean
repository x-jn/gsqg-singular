module

public import GsqgSingular.Spec
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Angular Fourier variables for the singular equation -/
noncomputable section
namespace GsqgSingular

def freq (k : Mode) : ℝ := Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)
def wedge (p q : Mode) : ℝ := (p.1 : ℝ) * q.2 - (p.2 : ℝ) * q.1

/-- Two minus signs from the Fourier derivatives cancel the sign in −u·∇θ. -/
def rhsTerm (α : ℝ) (a b : Mode → ℂ) (p q : Mode) : ℂ :=
  (wedge p q : ℂ) * (symbol α p : ℂ) * a p * b q

def rhs (α : ℝ) (a b : Mode → ℂ) (k : Mode) : ℂ :=
  ∑' p : Mode, rhsTerm α a b p (k - p)

/-- Inhomogeneous energy. The summability hypotheses are carried separately. -/
def hsWeight (m : ℕ) (k : Mode) : ℝ := (1 + freq k ^ 2) ^ m

def hsEnergy (m : ℕ) (a : Mode → ℂ) : ℝ :=
  ∑' k, hsWeight m k * ‖a k‖ ^ 2

/-- The scalar commutator after pairing the two equal-frequency factors. -/
def drift (α : ℝ) (p q : Mode) : ℝ :=
  wedge p q * (symbol α p - symbol α (p + q))

/-- Cyclic coefficient for a triad p + q + r = 0. -/
def cycle (α : ℝ) (m : ℕ) (p q r : Mode) : ℝ :=
  wedge p q * ((hsWeight m r - hsWeight m q) * (symbol α p - symbol α q) +
    (hsWeight m q - hsWeight m p) * (symbol α r - symbol α q))

end GsqgSingular
