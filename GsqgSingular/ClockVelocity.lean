/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Clock
public import GsqgSingular.Rescale

@[expose] public section

/-!
# The velocity for transport in the clock variable

The physical velocity is available separately as `velocityHistory`.
`advectionHistory` includes the derivative of the inverse clock and is
a continuous input for a flow solver on the whole prescribed interval.
-/

noncomputable section
open Set
namespace GsqgSingular.Clock
open SmoothStability

def multiply (a : ℝ) (f : Smooth) : Smooth :=
  ⟨a • f.val, contDiff_const.mul f.regular.1, fun x k => congrArg (a * ·) (f.regular.2 x k)⟩

private theorem observe_multiply (a : ℝ) (f : Smooth) (m : ℕ) :
    observe (multiply a f) m = a • observe f m := by
  apply lp.ext
  funext k
  change Real.sqrt (hsWeight m k) • fourier (a • f.val) k =
    a • Real.sqrt (hsWeight m k) • fourier f.val k
  rw [Rescale.fourier_smul, ← Complex.real_smul, smul_comm]

private theorem continuous_multiply {X : Type*} [TopologicalSpace X]
    {a : X → ℝ} {F : X → Smooth} (ha : Continuous a) (hF : Continuous F) :
    Continuous (fun p => multiply (a p) (F p)) := by
  apply continuous_induced_rng.mpr
  refine continuous_pi_iff.mpr fun m => ?_
  exact (ha.smul ((continuous_observe m).comp hF)).congr fun p =>
    (observe_multiply (a p) (F p) m).symm

variable {α T : ℝ} (hα : 1 < α) (hu : α ≤ 2) (B : ℝ)

def advection (f : Smooth) (t : ℝ) : Smooth × Smooth :=
  let c := (factor B (transported hα hu B f t))⁻¹
  let v := vector hα hu B f t
  (multiply c v.1, multiply c v.2)

theorem continuous_advection :
    Continuous (fun p : Smooth × ℝ => advection hα hu B p.1 p.2) :=
  (continuous_multiply (continuous_speed hα hu B) (continuous_vector hα hu B).fst).prodMk
    (continuous_multiply (continuous_speed hα hu B) (continuous_vector hα hu B).snd)

def advectionHistory (T : ℝ) : C(Smooth, C(Icc (0:ℝ) T, Smooth × Smooth)) :=
  ContinuousMap.curry ⟨_, (continuous_advection hα hu B).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))⟩

theorem advectionHistory_eq (f : Smooth) (t : Icc (0:ℝ) T) (x : Point) :
    ((advectionHistory hα hu B T f t).1.val x, (advectionHistory hα hu B T f t).2.val x) =
      (factor B (transported hα hu B f t))⁻¹ • physicalVelocity hα hu B f t x := rfl

theorem advectionHistory_of_le (f : Smooth) (t : Icc (0:ℝ) T)
    (h : h4 (transported hα hu B f t) ≤ B) (x : Point) :
    ((advectionHistory hα hu B T f t).1.val x, (advectionHistory hα hu B T f t).2.val x) =
      physicalVelocity hα hu B f t x := by
  rw [advectionHistory_eq, factor_eq_one h, inv_one, one_smul]

theorem advection_transport (f : Smooth) (t : Icc (0:ℝ) T) (x : Point) :
    HasDerivWithinAt (fun r => transported hα hu B f r x)
      (-(fderiv ℝ (transported hα hu B f t) x
        ((advectionHistory hα hu B T f t).1.val x, (advectionHistory hα hu B T f t).2.val x)))
      (Icc 0 T) t :=
  transport hα hu B f t.property x

end GsqgSingular.Clock
