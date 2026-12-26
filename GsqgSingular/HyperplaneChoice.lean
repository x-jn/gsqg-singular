module

public import GsqgSingular.HyperplaneAngle
public import GsqgSingular.HyperplaneStable

@[expose] public section

/-!
# Choice of projection and terminal vector in `ev:terminal`

The choice uses the zero-shear spectrum only. At equality of growth and
weight rates it uses the growing projection and the decaying normal, as
in the singular-strip statement.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set
open scoped RealInnerProductSpace
open Band (Space Scales Profile Mode)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε k a h : ℝ} {x y : Space ν}

abbrev Graph (ν : Measure ℝ) := Pair (Space ν)

def bandProjection (k a h : ℝ) (x y : Space ν) : Graph ν →L[ℝ] Graph ν :=
  if h ≤ k * a then project (pairRotation _) (growing x y) (modeTerminal x y) else 0

def bandTerminal (k a h : ℝ) (x y : Space ν) : Graph ν :=
  if h ≤ k * a then modeTerminal x y else meanTerminal ν

/-- This relation is independent of the varying coefficients and start time. -/
inductive Choice (ν : Measure ℝ) [IsProbabilityMeasure ν] (q k h : ℝ) :
    (Graph ν →L[ℝ] Graph ν) → Graph ν → Prop where
  | band {a : ℝ} {x y : Space ν} (ha : 0 < a) (hx : ⟪Band.e ν,x⟫ = 1)
      (hm : Mode ν q k 0 a x y) :
      Choice ν q k h (bandProjection k a h x y) (bandTerminal k a h x y)
  | stable (hk : Band.kc ν q 0 ≤ k) : Choice ν q k h 0 (meanTerminal ν)

theorem choice_exists (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k) (h : ℝ) :
    ∃ P Y, Choice ν q k h P Y := by
  rcases lt_or_ge k (Band.kc ν q 0) with hcut | hcut
  · obtain ⟨a,x,y,ha,hx,hm,_⟩ := Band.growing_mode s p hk le_rfl hcut
    exact ⟨_,_,.band ha hx hm⟩
  · exact ⟨_,_,.stable hcut⟩

private theorem mode_nonzero (hx : ⟪Band.e ν,x⟫ = 1) : x ≠ 0 := by
  intro hz
  simp [hz] at hx

namespace Choice

variable {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν} (w : Choice ν q k h P Y)
include w

theorem nonzero : Y ≠ 0 := by
  cases w with
  | band _ hx _ =>
    unfold bandTerminal
    split
    · exact modeTerminal_ne (mode_nonzero hx) _
    · exact meanTerminal_ne _
  | stable => exact meanTerminal_ne _

theorem projection (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k) :
    (∀ X, P (P X) = P X) ∧
      (∀ X, P (atFrequency s p k 0 X) = atFrequency s p k 0 (P X)) := by
  cases w with
  | band ha hx hm =>
    have he := mode_eigenpair s p hk le_rfl ha (mode_nonzero hx) hm
    unfold bandProjection
    split
    · exact ⟨project_idem he.pair,he.project_comm⟩
    · simp
  | stable => simp

theorem zero (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k)
    (hl : Band.sigma ν q k 0 < h) :
    P = 0 ∧ Y = meanTerminal ν := by
  cases w with
  | band ha hx hm =>
    rw [mode_sigma s p hk ha hx hm] at hl
    simp [bandProjection,bandTerminal,hl.not_ge]
  | stable => exact ⟨rfl,rfl⟩

theorem kernel (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k)
    (hh : 0 < h) (hl : h ≤ Band.sigma ν q k 0) (X : Graph ν) :
    P X = 0 ↔ bracket (pairRotation _) Y X = 0 := by
  cases w with
  | band ha hx hm =>
    rw [mode_sigma s p hk ha hx hm] at hl
    rw [bandProjection, bandTerminal, ite_eq_left hl, ite_eq_left hl]
    exact project_zero (mode_eigenpair s p hk le_rfl ha (mode_nonzero hx) hm).pair
  | stable hc =>
    rw [Band.sigma, Band.tauSq_stable s p hk le_rfl hc, Real.sqrt_zero, mul_zero] at hl
    exact (hh.not_ge hl).elim

/-- The binary choice is admissible for the actual terminal shear. -/
theorem nonneg (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k)
    {a t δ l u : ℝ} (z : Schedule a t δ) (hl : 0 ≤ l) (hu : u ∈ Icc a t)
    (he : z.lam u * l = k) :
    (z.evolution s p hl).NonnegOnPlane u Y := by
  subst k
  cases w with
  | band ha hx hm =>
    unfold bandTerminal
    split
    · exact z.mode_plane s p hl hu hk hm ha (mode_nonzero hx)
    · exact z.mean_plane s p hl hu
  | stable => exact z.mean_plane s p hl hu

/-- The projection and normal are actually unique, so the choice makes
no hidden dependence on time or the exterior parameters possible. -/
theorem unique (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k)
    {P' : Graph ν →L[ℝ] Graph ν} {Y' : Graph ν} (w' : Choice ν q k h P' Y') :
    P = P' ∧ Y = Y' := by
  cases w with
  | stable hc =>
    cases w' with
    | stable => exact ⟨rfl,rfl⟩
    | band ha hx hm =>
      exact ((Band.mode_in_band s p hk le_rfl ha (mode_nonzero hx) hm).not_ge hc).elim
  | band ha hx hm =>
    have hb := Band.mode_in_band s p hk le_rfl ha (mode_nonzero hx) hm
    cases w' with
    | stable hc => exact (hb.not_ge hc).elim
    | band ha' hx' hm' =>
      obtain ⟨_,_,_,_,_,_,_,_,hu⟩ := Band.growing_mode s p hk le_rfl hb
      obtain ⟨e₁,e₂,e₃⟩ := hu _ _ _ ha (mode_nonzero hx) hm
      obtain ⟨e₄,e₅,e₆⟩ := hu _ _ _ ha' (mode_nonzero hx') hm'
      rw [hx, one_smul] at e₂ e₃
      rw [hx', one_smul] at e₅ e₆
      rw [e₁, e₂, e₃, e₄, e₅, e₆]
      exact ⟨rfl,rfl⟩

end Choice
end GsqgSingular.Hyperplane
