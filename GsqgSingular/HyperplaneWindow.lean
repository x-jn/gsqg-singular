module

public import GsqgSingular.HyperplaneShort
public import GsqgSingular.HyperplanePerturbation
public import GsqgSingular.HyperplaneContinuation
public import GsqgSingular.PropagatorSelection

@[expose] public section

/-!
# The actual late window and the terminal selection

This module fixes the end time of the bracket condition and continues
the solution through the common final time. All scalar bounds are
derived from the frequency choice, scale separation and the uniform
closeness of the two physical parameters.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set GsqgSingular.Propagator
open Band (Scales Profile)

namespace Evolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {a t b u : ℝ} {F : ℝ → E} (S : Evolution E a t b)
variable (hF : IntervalIntegrable F volume a t)

/-- Select at time u and continue through t on the full horizon. -/
def pathTo (u : ℝ) (y : E) (z : ℝ) : ℝ → E :=
  tracePath S.contA hF (ContinuousLinearMap.id ℝ E) S.J.op S.J.op a u y z

theorem pathTo_orbit (hat : a ≤ t) (u : ℝ) (y : E) (z : ℝ) :
    S.Orbit F (S.pathTo hF u y z) := by
  have hs := tracePath_solves S.contA hF (ContinuousLinearMap.id ℝ E) S.J.op S.J.op
    (left_mem_Icc.mpr hat) u y z
  exact ⟨hs.1,hs.2.2⟩

theorem pathTo_selected (hu : u ∈ Icc a t) (y : E) (z : ℝ)
    (hi : IntervalIntegrable F volume a u) :
    EqOn (S.pathTo hF u y z) ((S.restrict le_rfl hu.2).selected y z hi) (Icc a u) :=
  tracePath_eq_selected S.contA hF (ContinuousLinearMap.id ℝ E) S.J.op
    (S.restrict le_rfl hu.2) (left_mem_Icc.mpr (hu.1.trans hu.2)) hu
    (fun _ _ _ => rfl) (fun _ => rfl) y z hi

theorem pathTo_full (hat : a ≤ t) (y : E) (z : ℝ) :
    EqOn (S.pathTo hF t y z) (S.selected y z hF) (Icc a t) :=
  tracePath_eq_selected S.contA hF (ContinuousLinearMap.id ℝ E) S.J.op S
    (left_mem_Icc.mpr hat) (right_mem_Icc.mpr hat)
    (fun _ _ _ => rfl) (fun _ => rfl) y z hF

end Evolution

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε a e t δ L μ l k η r₀ : ℝ}
variable {w : Schedule a t δ} {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}
variable {F : ℝ → Graph ν}

/-- The quantitative short-window assumptions. The parameter η measures
the combined discrepancy in scale and shear on the late interval. -/
structure Window (ν : Measure ℝ) [IsProbabilityMeasure ν] (q R L μ l k η r₀ e : ℝ)
    (w : Schedule a t δ) (P : Graph ν →L[ℝ] Graph ν) (Y : Graph ν) : Prop where
  tuned : Tuned ν q R μ l
  large : 1 ≤ L
  freq : k ∈ Ioc (0:ℝ) (7/2)
  choice : Choice ν q (l*k) (l*μ) P Y
  pos : 0 < r₀
  join : e ∈ Icc a t
  length : t - e ≤ 2 * L / (l * μ)
  final : w.lam t = l
  err : η ∈ Icc (0:ℝ) 1
  close : ∀ r ∈ Icc e t, |w.lam r - l| + w.shear r ≤ η

namespace Window

variable (v : Window ν q R L μ l k η r₀ e w P Y)

/-- The low-frequency choice of `𝒱_k F`, defined by exact Duhamel evolution. -/
def path (s : Scales q R ε) (p : Profile ε ν) (hF : IntervalIntegrable F volume a t) : ℝ → Graph ν :=
  (w.evolution s p v.freq.1.le).pathTo hF
    (if l * μ ≤ Band.sigma ν q (l*k) 0 then t else e) Y 0

theorem orbit (s : Scales q R ε) (p : Profile ε ν) (hF : IntervalIntegrable F volume a t) :
    (w.evolution s p v.freq.1.le).Orbit F (v.path s p hF) :=
  Evolution.pathTo_orbit _ hF (v.join.1.trans v.join.2) _ _ _

theorem plane (s : Scales q R ε) (p : Profile ε ν) :
    (w.evolution s p v.freq.1.le).NonnegOnPlane t Y := by
  have hk := mul_pos (v.tuned.pos s p) v.freq.1
  exact v.choice.nonneg s p hk w v.freq.1.le (right_mem_Icc.mpr (v.join.1.trans v.join.2))
    (by rw [v.final])

end Window

/-- The two estimates of `ev:short` imply the hypotheses of the
perturbative solver, including idempotence and commutation. -/
theorem window_perturbation (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {a t δ L μ l k η r₀ e : ℝ}
      {w : Schedule a t δ} {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}
      (v : Window ν q R L μ l k η r₀ e w P Y),
      C * cost L μ k * (D * η) ≤ 1 / 2 →
      ∀ hL : ContinuousOn (fun _ => atFrequency s p (l*k) 0) (Icc e t),
      Perturbation ((w.evolution s p v.freq.1.le).restrict v.join.1 le_rfl)
        hL P (l*k) (radius (l*μ) r₀) (C * cost L μ k) (D * η) := by
  have hkc := Band.kc_pos s p le_rfl (Band.Bstar_pos s p)
  have hl₀ : 0 < 3 / 4 * Band.kc ν q 0 := by positivity
  obtain ⟨C,hC,hest⟩ := short_inverse s p
  obtain ⟨D,hD,herr⟩ := short_perturbation s p hl₀ (Band.kc ν q 0 + 1)
  refine ⟨C,D,hC,hD,?_⟩
  intro a t δ L μ l k η r₀ e w P Y v hsmall hL
  have hk := mul_pos (v.tuned.pos s p) v.freq.1
  have hproj := v.choice.projection s p hk
  have hcost := cost_pos (zero_lt_one.trans_le v.large) v.tuned.small.1 k
  refine ⟨v.join.2,hk,(radius_continuous _ _).continuousOn,
    fun _ _ => radius_pos v.pos _ _, (mul_pos hC hcost).le,
    mul_nonneg hD.le v.err.1, hsmall,hproj.1,fun _ _ => hproj.2,?_,
    hest v.tuned v.large v.freq v.choice v.length v.pos hL⟩
  intro r hr X
  have hr' := Icc_subset_Icc_left v.join.1 hr
  have hb : w.lam r ≤ Band.kc ν q 0 + 1 := by
    linarith only [v.tuned.upper,le_abs_self (w.lam r - l),w.shear_nonneg _ hr',
      v.close r hr,v.err.2]
  exact herr w v.freq v.tuned.lower r hr' hb (v.close r hr) X

end GsqgSingular.Hyperplane
