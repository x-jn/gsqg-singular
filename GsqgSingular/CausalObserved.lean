/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalFrame
public import GsqgSingular.FiniteHistory
public import GsqgSingular.StripLimitTrace
public import GsqgSingular.Shift

@[expose] public section

/-!
# Measured gradients of clocked trial fields

The finite initial datum determines a common clock and common transport
for all the strips. The trial window need only provide smooth periodic
profiles. No support or plateau condition enters the observation map.
The subtraction of one in each summand is retained for the physical
kernel estimates, and disappears exactly in the velocity law.
-/

noncomputable section
open Set
open scoped ContDiff
namespace GsqgSingular.Causal.Observed

open Schauder FiniteHistory SmoothStability
variable {α T t : ℝ} {W : ℕ → Window} {lo hi : ℕ → ℝ}
  (hα : 1 < α) (hu : α ≤ 2) (B : ℝ) (hT : 0 < T) (n : ℕ)

/-- Profile prefix in equation `gc:observed`. The last index is included. -/
def centered (x : Trials W lo hi) (i : ℕ) : Path := fun t z =>
  ∑ k ∈ Finset.range (i+1), amplitude x k * (strip hα hu B hT n x k t z - 1)

/-- The physical velocity, with no factor from the auxiliary clock. -/
def speed (x : Trials W lo hi) (i : ℕ) : Velocity := fun t z =>
  ∑ k ∈ Finset.range (i+1), amplitude x k • Synthesis.velocity α (strip hα hu B hT n x k t) z

/-- The observed matrix on the trial, in the fixed coordinates. -/
def matrix (x : Trials W lo hi) (i : ℕ) (t : ℝ) : MovingFrame.Mat :=
  fderiv ℝ (Synthesis.velocity α (centered hα hu B hT n x i t)) 0

theorem strip_even (x : Trials W lo hi) (i : ℕ) (ht : t ∈ Icc 0 T) (z : Point) :
    strip hα hu B hT n x i t (-z) = strip hα hu B hT n x i t z :=
  Clock.clockPassive_even hα hu B hT (profile x i) (datum_even n x)
    (x.1 i).property.2.1 ht z

theorem strip_value (x : Trials W lo hi) (i : ℕ) (ht : t ∈ Icc 0 T) (z : Point) :
    strip hα hu B hT n x i t z ∈ Icc 0 1 := by
  unfold strip
  rw [Clock.clockPassive_pullback hα hu B hT _ _ ⟨t, ht⟩]
  exact (x.1 i).property.1 _

theorem centered_regular (x : Trials W lo hi) (i : ℕ) (ht : t ∈ Icc 0 T) :
    SmoothPeriodic (centered hα hu B hT n x i t) := by
  refine ⟨ContDiff.sum (fun k _ => contDiff_const.mul
    ((strip_regular hα hu B hT n x k ht).1.sub contDiff_const)), ?_⟩
  intro z m
  exact Finset.sum_congr rfl fun k _ => congrArg (fun r : ℝ => amplitude x k * (r - 1))
    ((strip_regular hα hu B hT n x k ht).2 z m)

theorem velocity_eq (x : Trials W lo hi) (i : ℕ) (ht : t ∈ Icc 0 T) :
    Synthesis.velocity α (centered hα hu B hT n x i t) = speed hα hu B hT n x i t := by
  obtain ⟨hc, hv, hp, hl⟩ := StripLimit.velocity_sum_law hu (Finset.range (i+1))
    (amplitude x) (fun k => strip hα hu B hT n x k t)
    (fun k _ => strip_regular hα hu B hT n x k ht)
  have h := centered_regular hα hu B hT n x i ht
  refine FourierUnique.velocity_unique (Synthesis.velocity_smooth hu h).continuous hv
    (Synthesis.velocity_periodic _ _) hp (Synthesis.velocity_law hu h) ?_
  have he : centered hα hu B hT n x i t =
      fun z => (∑ k ∈ Finset.range (i+1), amplitude x k * strip hα hu B hT n x k t z) -
        ∑ k ∈ Finset.range (i+1), amplitude x k := by
    funext z
    simp only [centered, mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [he]
  exact Shift.velocity_sub_const hc hl _

theorem matrix_speed (x : Trials W lo hi) (i : ℕ) (ht : t ∈ Icc 0 T) :
    matrix hα hu B hT n x i t = fderiv ℝ (speed hα hu B hT n x i t) 0 := by
  rw [matrix, velocity_eq hα hu B hT n x i ht]

theorem matrix_sum (x : Trials W lo hi) (i : ℕ) (ht : t ∈ Icc 0 T) :
    matrix hα hu B hT n x i t =
      ∑ k ∈ Finset.range (i+1), amplitude x k •
        fderiv ℝ (Synthesis.velocity α (strip hα hu B hT n x k t)) 0 := by
  rw [matrix_speed hα hu B hT n x i ht]
  let v := fun k => Synthesis.velocity α (strip hα hu B hT n x k t)
  have hd (k : ℕ) : DifferentiableAt ℝ (v k) 0 :=
    (Synthesis.velocity_smooth hu (strip_regular hα hu B hT n x k ht)).differentiable (by simp) _
  have hf : ∀ k ∈ Finset.range (i+1), DifferentiableAt ℝ (amplitude x k • v k) 0 :=
    fun k _ => (hd k).const_smul _
  change fderiv ℝ (fun z => ∑ k ∈ Finset.range (i+1), (amplitude x k • v k) z) 0 = _
  rw [fderiv_fun_sum hf]
  exact Finset.sum_congr rfl fun k _ => fderiv_const_smul (hd k) (amplitude x k)

theorem matrix_succ (x : Trials W lo hi) (i : ℕ) (ht : t ∈ Icc 0 T) :
    matrix hα hu B hT n x (i+1) t = matrix hα hu B hT n x i t +
      amplitude x (i+1) • fderiv ℝ (Synthesis.velocity α (strip hα hu B hT n x (i+1) t)) 0 := by
  rw [matrix_sum hα hu B hT n x (i+1) ht, matrix_sum hα hu B hT n x i ht, Finset.sum_range_succ]

theorem trace (x : Trials W lo hi) (i : ℕ) (ht : t ∈ Icc 0 T) :
    MovingFrame.traceless (matrix hα hu B hT n x i t) := by
  have hh := centered_regular hα hu B hT n x i ht
  have hd := Synthesis.velocity_smooth hu hh
  have he := congrFun (FourierDeriv.divergence_free (hd.of_le (by simp))
    (Synthesis.velocity_periodic _ _) (Synthesis.velocity_law hu hh)) 0
  have hu' := (hd.differentiable (by simp) 0).hasFDerivAt
  unfold FourierDeriv.divergence at he
  rw [hu'.fst.fderiv, hu'.snd.fderiv] at he
  exact he

theorem gradient_continuous (i : ℕ) :
    Continuous fun z : Trials W lo hi × Time T =>
      fderiv ℝ (Synthesis.velocity α (strip hα hu B hT n z.1 i z.2)) 0 := by
  have hc : Continuous (fun z : Trials W lo hi × Time T =>
      FiniteHistory.history hα hu B hT n i z.1 z.2) :=
    ((FiniteHistory.history hα hu B hT n i).continuous.comp continuous_fst).eval continuous_snd
  have hd := (TorusFlow.family_vector ((continuous_drift hu).comp hc)).deriv.continuous
  exact hd.comp (continuous_id.prodMk continuous_const)

theorem matrix_continuous (i : ℕ) :
    Continuous fun z : Trials W lo hi × Time T => matrix hα hu B hT n z.1 i z.2 := by
  have hc : Continuous fun z : Trials W lo hi × Time T =>
      ∑ k ∈ Finset.range (i+1), amplitude z.1 k •
        fderiv ℝ (Synthesis.velocity α (strip hα hu B hT n z.1 k z.2)) 0 :=
    continuous_finsetSum _ fun k _ => ((continuous_amplitude k).comp continuous_fst).smul
      (gradient_continuous hα hu B hT n k)
  exact hc.congr fun z => (matrix_sum hα hu B hT n z.1 i z.2.property).symm

end GsqgSingular.Causal.Observed
