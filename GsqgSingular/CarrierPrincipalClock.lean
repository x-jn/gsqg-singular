/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPrincipalBounds
public import GsqgSingular.CarrierPrincipalTime
public import GsqgSingular.HyperplaneWaveScale

@[expose] public section

/-!
# Two clocks for the principal mode

The polynomial loss Q^i occurs only before the late interval. In the
unweighted norm it is paid by the exact early amplitude r₀ exp(−c₀ L).
The late comparison uses the same normalized jet as the frozen carrier.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
namespace GsqgSingular.Carrier.Principal
open Set Filter Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph
open scoped ComplexConjugate ENNReal

variable {ε R M c₀ : ℝ} {m i : ℕ}

def reference (P : Moving) (u : Jet (domain ε) m) : C(P.Time, Jet (domain ε) m) :=
  ⟨fun t => P.r t • u, by unfold Moving.r Propagator.amplitude; fun_prop⟩

theorem reference_apply (P : Moving) (u : Jet (domain ε) m) (t : P.Time) :
    reference P u t = P.r t • u := rfl

theorem pay_early (i m : ℕ) (R : ℝ) (hc : 0 < c₀) :
    ∀ᶠ L : ℝ in atTop,
      2 * Real.exp R * 2^m ≤ Hyperplane.scaleQ L ∧
      Hyperplane.scaleQ L ^ i ≤ Real.exp (c₀ * L) := by
  filter_upwards [Hyperplane.scaleQ_tendsto.eventually_ge_atTop (2 * Real.exp R * 2^m),
    Hyperplane.scale_vs_exp (i:ℝ) hc] with L hf h
  rw [Real.rpow_natCast] at h
  exact ⟨hf,h⟩


def InTime (P : Moving) (i : ℕ) (u : Jet (domain ε) m)
    (U : C(P.Time, Jet (domain ε) m)) : Prop :=
  (∀ t : P.Time, (t:ℝ) ∈ P.I → ‖U t‖ ≤ P.Q^i * P.re) ∧
  ∀ t : P.Time, (t:ℝ) ∈ P.J →
    ‖U t - reference P u t‖ ≤ P.Q^(-(1/4):ℝ) * P.r t

namespace InTime
variable {P : Moving} {u : Jet (domain ε) m} {U : C(P.Time, Jet (domain ε) m)}
    (h : InTime P i u U)

include h

theorem late (hQ : 1 ≤ P.Q) (hu : ‖u‖ ≤ M) (t : P.Time) (ht : (t:ℝ) ∈ P.J) :
    ‖U t‖ ≤ (1+M) * P.r t := by
  have h₁ := P.r_pos t
  have h₂ : P.Q ^ (-(1/4):ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hQ (by norm_num)
  have hv : ‖reference P u t‖ ≤ M * P.r t := by
    rw [reference_apply, norm_smul, Real.norm_of_nonneg h₁.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hu h₁.le
  rw [add_mul]
  have ht₀ := norm_add_le (U t - reference P u t) (reference P u t)
  rw [sub_add_cancel] at ht₀
  exact ht₀.trans (add_le_add
    ((h.2 t ht).trans (mul_le_mul_of_nonneg_right h₂ h₁.le)) hv)

theorem uniform (hQ : 1 ≤ P.Q) (hu : ‖u‖ ≤ M)
    (hp : P.Q^i ≤ Real.exp (P.h * P.S)) (t : P.Time) :
    ‖U t‖ ≤ (1+M) * P.r₀ := by
  have hM := (norm_nonneg _).trans hu
  rcases P.cover t with ht | ht

  · refine (h.1 t ht).trans ((mul_le_mul_of_nonneg_right hp P.re_pos.le).trans ?_)
    have he : Real.exp (P.h * P.S) * P.re = P.r₀ := by
      rw [Moving.re,Moving.r,Propagator.amplitude,mul_left_comm,← Real.exp_add,
        mul_neg,add_neg_cancel,Real.exp_zero,mul_one]
    rw [he]
    exact le_mul_of_one_le_left P.rpos.le (le_add_of_nonneg_right hM)
  have he : P.r 0 = P.r₀ := by simp [Moving.r, Propagator.amplitude]
  exact (h.late hQ hu t ht).trans
    (mul_le_mul_of_nonneg_left ((P.r_mono t.property.2).trans_eq he) (by positivity))

variable (h₀ : 0 < ε) (hε : ε ≤ 1/10) (G : Grid) (K : ℝ)

theorem early_mass (hf : P.f ≤ R) (hc : 2 * Real.exp R * 2^m ≤ P.Q) :
    P.sliceMass P.I (ell G (ENNReal.ofReal K) P.W h₀ hε U) ≤ P.Q^(i+1) := by
  have hq := pow_nonneg P.Qpos.le i
  rw [pow_succ']
  refine (slice_bound h₀ hε G P U hf hq ?_).trans (mul_le_mul_of_nonneg_right hc hq)
  intro t ht
  rw [P.allowance_early ht.2]
  exact h.1 t ht


theorem late_mass (hf : P.f ≤ R) (hQ : 1 ≤ P.Q) (hu : ‖u‖ ≤ M) :
    P.sliceMass P.J (ell G (ENNReal.ofReal K) P.W h₀ hε U) ≤
      2 * Real.exp R * 2^m * (1+M) := by
  have hM := (norm_nonneg _).trans hu
  refine slice_bound h₀ hε G P U hf (by positivity) ?_
  intro t ht
  rw [P.allowance_late ht.1]
  exact h.late hQ hu t ht

theorem late_error (hf : P.f ≤ R) :
    P.sliceMass P.J (ell G (ENNReal.ofReal K) P.W h₀ hε U -
      ell G (ENNReal.ofReal K) P.W h₀ hε (reference P u)) ≤
      2 * Real.exp R * 2^m * P.Q^(-(1/4):ℝ) := by
  refine slice_difference h₀ hε G P U (reference P u) hf (Real.rpow_nonneg P.Qpos.le _) ?_
  intro t ht
  rw [P.allowance_late ht.1]
  exact h.2 t ht

theorem pair (hQ : 1 ≤ P.Q) (hu : ‖u‖ ≤ M)
    (hp : P.Q^i ≤ Real.exp (P.h * P.S))
    {V : Weights P.Time} {K' : ℝ≥0∞}
    {u' v' : Space G K' V (domain ε) m}
    (hw : ∀ t, V.w t = 1) (hω : ∀ t, V.ω t = 1) (hρ : ∀ t, V.ρ t ≤ R)
    (he : ∀ j, coeff u' j = coeff (ell G (ENNReal.ofReal K) P.W h₀ hε U) j)
    (hv : ∀ j, coeff v' j = coeff (primitive G (ENNReal.ofReal K) P.W h₀ hε U) j) :

    ‖u'‖ + ‖v'‖ ≤ (4 * Real.exp R * 2^m * (1+M)) * P.r₀ := by
  have hM := (norm_nonneg _).trans hu
  have hr := P.rpos
  rw [mul_assoc _ (1+M)]
  exact plain_pair h₀ hε G _ P.W U hw hω hρ (by positivity) (h.uniform hQ hu hp) he hv

end InTime

end GsqgSingular.Carrier.Principal
