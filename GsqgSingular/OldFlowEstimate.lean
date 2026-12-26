/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowAC

@[expose] public section

/-!
# The common growth coefficient on a late interval

The equation for a comparison vector only needs absolute bounds on both
off-diagonal entries. The central equation needs signed bounds about the
same growth rate. The latter rate does not enter the final exponential loss.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MeasureTheory Filter Stretch

/-- The entries are in physical time, including the clock factor. -/
structure Channel (A : Entries) (η z E : ℝ) : Prop where
  diag₁ : |A.a| ≤ E
  diag₂ : |A.d| ≤ E
  upper : |η * A.b| ≤ z + E
  lower : |A.c| ≤ η * (z + E)

structure Central (A : Entries) (η z E : ℝ) : Prop where
  diag₁ : |A.a| ≤ E
  diag₂ : |A.d| ≤ E
  upper : |η * A.b - z| ≤ E
  lower : |A.c - η * z| ≤ η * E

def weight (η : ℝ) (p : Point) : ℝ := (η*p.1)^2 + p.2^2

def mass (η : ℝ) (p : Point) : ℝ := η*p.1 + p.2

variable {A : Entries} {η ρ z E x y : ℝ}

/-- The symmetric part is estimated in the scaled norm, with sharp coefficient z. -/
theorem Channel.energy (h : Channel A η z E) (hη : 0 ≤ η) (x y : ℝ) :
    η^2*x*(A.a*x + A.b*y) + y*(A.c*x + A.d*y) ≤
      (z + 2*E) * ((η*x)^2 + y^2) := by
  have hz := (abs_nonneg _).trans h.upper
  have hu : |η^2*A.b + A.c| ≤ 2*η*(z+E) := by
    refine (abs_add_le _ _).trans ?_
    rw [sq,mul_assoc η η,abs_mul,abs_of_nonneg hη]
    linarith only [h.lower,mul_le_mul_of_nonneg_left h.upper hη]
  have ht : (η^2*A.b + A.c)*(x*y) ≤ (z+E)*((η*x)^2+y^2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul x y]
    have hs := mul_le_mul_of_nonneg_right hu (mul_nonneg (abs_nonneg x) (abs_nonneg y))
    have hg := mul_nonneg hz (sq_nonneg (η*|x|-|y|))
    rw [sub_sq,mul_pow,sq_abs,sq_abs] at hg
    linarith only [hs,hg]
  have ha := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h.diag₁) (sq_nonneg (η*x))
  have hd := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h.diag₂) (sq_nonneg y)
  linarith only [ha,hd,ht]

theorem mass_controls (hx : 0 ≤ x) (hη : 0 ≤ η) (hy : -η*x/2 ≤ y) :
    η*x + |y| ≤ 3*(η*x+y) := by
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h]
    linarith only [mul_nonneg hη hx,h]
  · rw [abs_of_nonpos h]
    linarith only [hy]

theorem Central.growth (h : Central A η z E) (hη : 0 ≤ η)
    (hx : 0 ≤ x) (hy : -η*x/2 ≤ y) (hρ : 0 ≤ ρ) :
    (z-6*E)*(η*x+y) ≤ ρ*x + η*(A.a*x+A.b*y) + (A.c*x+A.d*y) := by
  have he := (abs_nonneg _).trans h.diag₁
  have hl : -(2*η*E) ≤ η*A.a + (A.c - η*z) := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h.diag₁).1 hη, (abs_le.mp h.lower).1]
  have hu : |η*A.b-z+A.d| ≤ 2*E :=
    (abs_add_le _ _).trans (by linarith only [h.diag₂,h.upper])
  have hu' := (neg_le_abs ((η*A.b-z+A.d)*y))
  rw [abs_mul] at hu'
  have hc := mul_le_mul_of_nonneg_left (mass_controls hx hη hy) he
  linarith only [hu',mul_le_mul_of_nonneg_right hu (abs_nonneg y),
    mul_le_mul_of_nonneg_right hl hx,hc,mul_nonneg hρ hx]

theorem ratio_algebra {r s m m' W : ℝ} (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hm : 0 ≤ m)
    (hW : 0 ≤ W) (hY : (η*x)^2 ≤ W) (hs : s ≤ (z+2*E)*W)
    (hg : (z-6*E)*m ≤ m') (hr : r = 2*η*ρ*x^2 + 2*s) :
    r * (η*m)^2 - W*(2*(η*m)*(ρ*m + η*m')) ≤ 16*E*W*(η*m)^2 := by
  have he := mul_le_mul_of_nonneg_right hs (sq_nonneg (η*m))
  have hl := mul_le_mul_of_nonneg_left hg (mul_nonneg (mul_nonneg hW (sq_nonneg η)) hm)
  have hb := mul_le_mul_of_nonneg_left hY
    (mul_nonneg (mul_nonneg hη hρ) (sq_nonneg m))
  rw [hr]
  linarith only [he,hl,hb]

theorem mass_pos {p : Point} (hx : 0 < p.1) (hη : 0 < η) (hy : -η*p.1/2 ≤ p.2) :
    0 < mass η p := by
  unfold mass
  linarith only [mul_pos hη hx,hy]

theorem mass_bounds {p : Point} (hx : 0 ≤ p.1) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hy : -η*p.1/2 ≤ p.2) : η * normE p ≤ 3 * mass η p ∧ mass η p ≤ 2 * normE p := by
  have hl := mul_le_mul_of_nonneg_left (normE_upper p) hη
  rw [abs_of_nonneg hx] at hl
  unfold mass
  constructor
  · linarith only [hl,mass_controls hx hη hy,
      mul_le_mul_of_nonneg_right hη' (abs_nonneg p.2)]
  · linarith only [mul_le_mul_of_nonneg_right hη' hx,(le_abs_self _).trans (normE_fst p),
      (le_abs_self _).trans (normE_snd p)]

theorem weight_bounds (hη : 0 ≤ η) (hη' : η ≤ 1) (p : Point) :
    (η * normE p)^2 ≤ weight η p ∧ weight η p ≤ (normE p)^2 := by
  have he : η ^ 2 ≤ 1 := by nlinarith only [hη,hη']
  rw [mul_pow,normE_sq,weight,mul_pow]
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_right he (sq_nonneg p.1),
    mul_le_mul_of_nonneg_right he (sq_nonneg p.2)]

end GsqgSingular.OldFlow
end
