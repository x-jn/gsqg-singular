/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Series
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

/-!
# Locality of the first and second variations

If a power series acts separately at each time, both its first and
second variations act separately there. This lets a time multiplier
pass through either designated input of the derivative, even though
the supremum in the norm is taken before the frequency sum.
-/

noncomputable section
set_option maxHeartbeats 720000
open Filter
open scoped Topology
namespace GsqgSingular.Horizontal.Series

variable {T X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {m : ℕ} {A B : ℝ}
    {p : FormalMultilinearSeries ℂ X X} {x y u v : X}

/-- A separating family of observations, indexed by time and frequency. -/
structure Observations (T X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] where
  eval : T → ℤ → X →L[ℂ] Y
  ext : ∀ {x y : X}, (∀ t i, eval t i x = eval t i y) → x = y

namespace Observations

variable (O : Observations T X Y)

def Same (t : T) (x y : X) := ∀ i, O.eval t i x = O.eval t i y

def Local (p : FormalMultilinearSeries ℂ X X) (A : ℝ) :=
  ∀ (t : T) (x y : X), A * ‖x‖ < 1 → A * ‖y‖ < 1 → O.Same t x y → O.Same t (p.sum x) (p.sum y)

def Scalar (M : X →L[ℂ] X) (σ : T → ℂ) :=
  ∀ t i x, O.eval t i (M x) = σ t • O.eval t i x

variable {O} {t : T} {M : X →L[ℂ] X} {σ : T → ℂ}

theorem Same.line (h : O.Same t x y) (h' : O.Same t u v) (s : ℂ) :
    O.Same t (x + s • u) (y + s • v) := by
  intro i
  rw [map_add, map_add, map_smul, map_smul, h i, h' i]

theorem Scalar.same (h : O.Scalar M σ) (t : T) (u : X) : O.Same t (M u) (σ t • u) := by
  intro i
  rw [h, map_smul]

end Observations

theorem line_deriv (x u : X) (s : ℂ) : HasDerivAt (fun t : ℂ => x + t • u) u s := by
  simpa only [one_smul] using ((hasDerivAt_id' s).smul_const u).const_add x

theorem line_small (hx : A * ‖x‖ < 1) (u : X) :
    ∀ᶠ s : ℂ in 𝓝 0, A * ‖x + s • u‖ < 1 := by
  have hc : Continuous (fun s : ℂ => A * ‖x + s • u‖) := by fun_prop
  exact (hc.tendsto 0).eventually (gt_mem_nhds (by simpa using hx))

variable [CompleteSpace X]

theorem Bound.line (hp : Bound p m B A) (hx : A * ‖x‖ < 1) (u : X) :
    HasDerivAt (fun s : ℂ => p.sum (x + s • u)) (p.derivSeries.sum x u) 0 := by
  have hd := line_deriv x u 0
  have ha : HasFDerivAt p.sum (p.derivSeries.sum x) (x + (0 : ℂ) • u) := by
    rw [zero_smul,add_zero]
    exact FormalMultilinearSeries.hasFDerivAt_sum (hp.in_radius hx)
  exact ha.comp_hasDerivAt _ hd

theorem Bound.second_line (hp : Bound p m B A) (hx : A * ‖x‖ < 1) (u v : X) :
    HasDerivAt (fun s : ℂ => p.derivSeries.sum (x + s • u) v)
      (p.derivSeries.derivSeries.sum x u v) 0 := by
  have hd := line_deriv x u 0
  have ha : HasFDerivAt p.derivSeries.sum (p.derivSeries.derivSeries.sum x)
      (x + (0 : ℂ) • u) := by
    rw [zero_smul,add_zero]
    exact FormalMultilinearSeries.hasFDerivAt_sum (hp.deriv.in_radius hx)
  simpa only [Function.comp_apply, map_zero, add_zero] using
    (ha.comp_hasDerivAt 0 hd).clm_apply (hasDerivAt_const (0:ℂ) v)

namespace Observations

variable {O : Observations T X Y} {t : T} {M : X →L[ℂ] X} {σ : T → ℂ}

theorem Local.derivative (h : O.Local p A) (hp : Bound p m B A)
    (hx : A * ‖x‖ < 1) (hy : A * ‖y‖ < 1) (he : O.Same t x y) (hf : O.Same t u v) :
    O.Same t (p.derivSeries.sum x u) (p.derivSeries.sum y v) := by
  intro i
  have h₁ := (O.eval t i).hasFDerivAt.comp_hasDerivAt (0:ℂ) (hp.line hx u)
  have h₂ := (O.eval t i).hasFDerivAt.comp_hasDerivAt (0:ℂ) (hp.line hy v)
  refine h₁.unique (h₂.congr_of_eventuallyEq ?_)
  filter_upwards [line_small hx u, line_small hy v] with s hs hs'
  exact h t _ _ hs hs' (he.line hf s) i

theorem Local.second (h : O.Local p A) (hp : Bound p m B A)
    (hx : A * ‖x‖ < 1) (hy : A * ‖y‖ < 1) (he : O.Same t x y) (hf : O.Same t u v)
    (w : X) : O.Same t (p.derivSeries.derivSeries.sum x u w)
      (p.derivSeries.derivSeries.sum y v w) := by
  intro i
  have h₁ := (O.eval t i).hasFDerivAt.comp_hasDerivAt (0:ℂ) (hp.second_line hx u w)
  have h₂ := (O.eval t i).hasFDerivAt.comp_hasDerivAt (0:ℂ) (hp.second_line hy v w)
  refine h₁.unique (h₂.congr_of_eventuallyEq ?_)
  filter_upwards [line_small hx u, line_small hy v] with s hs hs'
  exact h.derivative hp hs hs' (he.line hf s) (fun _ => rfl : O.Same t w w) i

theorem Local.first_scalar (h : O.Local p A) (hp : Bound p m B A)
    (hm : O.Scalar M σ) (hx : A * ‖x‖ < 1) (u : X) :
    M (p.derivSeries.sum x u) = p.derivSeries.sum x (M u) := by
  refine O.ext fun t i => ?_
  rw [hm]
  have he := h.derivative hp hx hx (fun _ => rfl : O.Same t x x) (hm.same t u) i
  rwa [map_smul, map_smul, eq_comm] at he

theorem Local.second_scalar (h : O.Local p A) (hp : Bound p m B A)
    (hm : O.Scalar M σ) (hx : A * ‖x‖ < 1) (u v : X) :
    M (p.derivSeries.derivSeries.sum x u v) = p.derivSeries.derivSeries.sum x (M u) v := by
  refine O.ext fun t i => ?_
  rw [hm]
  have he := h.second hp hx hx (fun _ => rfl : O.Same t x x) (hm.same t u) v i
  rwa [map_smul, smul_apply, map_smul, eq_comm] at he

end Observations
end GsqgSingular.Horizontal.Series
