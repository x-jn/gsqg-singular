/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateGraphClock

@[expose] public section

/-!
# Potential residual of the initial primitive

S v denotes (B - B̂) y v and R f v denotes -B̂ f v. Both exterior
compositions include ν⁻¹. The variable d in source is λ⁻¹ ∂ₛ U, so
its zero Fourier coefficient must be retained.
-/

noncomputable section
namespace GsqgSingular.LateStart

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def shear (S : X → X) (R : X → X → X) (f v : X) : X :=
  S v + R f v + (1/2 : ℂ) • R v v

def nonlinear (S : X → X) (R : X → X → X) (Q E₀ E₁ : X → X) (f v : X) : X :=
  shear S R f v + (Q (f+v) - Q f) + (E₀ (f+v) - E₀ f) + E₁ (f+v)

def source (Ad : X →L[ℂ] X) (N : X → X) (v d : X) := Ad v + N v - d

def mixed (Q : X → X) (f v : X) := Q (f+v) - Q f - Q v

/-- e = ηℓ, g = ηrZ₁, t is the localized tail, a and b are the
two contributions in (pk:cancel). The derivative terms in v are
kept in the first and fourth summands. -/
theorem source_split (Ad : X →L[ℂ] X) (S : X → X) (R : X → X → X)
    (Q E₀ E₁ : X → X) (f v e g t a b : X) :
    source Ad (nonlinear S R Q E₀ E₁ f) v (a+b) =
      Ad (v-(e+t)) + (Ad e - a) + (Ad t + Q (g+t) - b) +
      (Q v - Q (e+t)) + (Q (e+t) - Q (g+t)) + mixed Q f v +
      shear S R f v + (E₀ (f+v) - E₀ f) + E₁ (f+v) := by
  simp only [source, nonlinear, mixed, map_sub, map_add]
  abel

theorem nonlinear_sub (S : X → X) (R : X → X → X)
    (Q E₀ E₁ : X → X) (f u v : X) :
    nonlinear S R Q E₀ E₁ f u - nonlinear S R Q E₀ E₁ f v =
      (shear S R f u - shear S R f v) + (Q (f+u) - Q (f+v)) +
      (E₀ (f+u) - E₀ (f+v)) + (E₁ (f+u) - E₁ (f+v)) := by
  unfold nonlinear
  abel

end GsqgSingular.LateStart
