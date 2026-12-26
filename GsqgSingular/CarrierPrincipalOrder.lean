/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPrincipalClock
public import GsqgSingular.PropagatorCompatibility
public import GsqgSingular.PropagatorLift

@[expose] public section

/-!
# Compatibility of principal waves at different orders

A single lifted trajectory gives all lower orders, with unchanged
amplitude weights and unchanged exponent in the early estimate.
The Fourier pair, its primitive and the time derivative commute with
this restriction.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
namespace GsqgSingular.Carrier.Principal

open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph Propagator MeasureTheory WeightedStep
open scoped ENNReal

variable {α ε R C : ℝ} {φ : ℝ → ℝ} {n m i : ℕ}
    {P : Moving} {T : Type*} [TopologicalSpace T]

def down (h : 0+n ≤ m) (U : C(T, Jet (domain ε) m)) :
    C(T, Jet (domain ε) n) :=
  (derivativeCLM (domain ε) m h).toContinuousMap.comp U

theorem down_apply (h : 0+n ≤ m) (U : C(T, Jet (domain ε) m)) (t : T) :
    down h U t = derivativeCLM (domain ε) m h (U t) := rfl

theorem down_norm (h : 0+n ≤ m) (U : C(T, Jet (domain ε) m)) (t : T) :
    ‖down h U t‖ ≤ ‖U t‖ :=
  norm_shiftLinear_le _ m h (U t)

variable {u : Jet (domain ε) m} {U V : C(P.Time, Jet (domain ε) m)}

theorem InTime.lower (hu : InTime P i u U) (h : 0+n ≤ m) :
    InTime P i (derivativeCLM (domain ε) m h u) (down h U) := by
  refine ⟨fun t ht => (down_norm h U t).trans (hu.1 t ht),?_⟩
  intro t ht
  have hd := down_norm h (U - reference P u) t
  have he : derivativeCLM (domain ε) m h (P.r t • u) =
      P.r t • derivativeCLM (domain ε) m h u :=
    map_smul ((derivativeCLM (domain ε) m h).restrictScalars ℝ) _ _
  rw [down_apply,sub_apply,reference_apply,map_sub,he] at hd
  exact hd.trans (hu.2 t ht)

theorem time_down (hu : P.TimeDeriv U V) (h : 0+n ≤ m) :
    P.TimeDeriv (down h U) (down h V) := by
  intro t ht
  let d := (derivativeCLM (domain ε) m h).restrictScalars ℝ
  have he (W : C(P.Time, Jet (domain ε) m)) (s) (hs : s ∈ Set.Icc P.a 0) :
      extend (down h W) s = d (extend W s) := by
    rw [extend_on _ hs,extend_on _ hs]
    rfl
  rw [he _ t ht]
  exact (d.hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)).congr_of_mem (he _ ) ht

variable (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε)

include σ in
theorem down_rate (h : 0+n ≤ m) (l B : C(T, ℝ)) (Y : C(T, Jet (domain ε) m)) :
    down h (rate w l B Y) = rate w l B (down h Y) := by
  have hprob := w.bump.probability
  apply ContinuousMap.ext
  intro t
  rw [down_apply,rate_apply,rate_apply,down_apply]
  apply w.compatible h
  rw [w.embed_generator σ,w.embed_generator σ,w.embed_derivative_zero h]

include σ in
theorem lower_rate {l B : C(P.Time, ℝ)} (hu : P.TimeDeriv U (rate w l B U))
    (h : 0+n ≤ m) : P.TimeDeriv (down h U) (rate w l B (down h U)) := by
  rw [←down_rate w σ]
  exact time_down hu h

theorem down_value (h : 0+n ≤ m) (v : Jet (domain ε) m) :
    value 0 (derivativeCLM (domain ε) m h v) = value 0 v := by
  funext y
  by_cases hy : y ∈ domain ε
  · rw [value_inside _ hy, value_inside _ hy, coord_derivativeCLM]
    rfl
  · rw [value_outside _ hy, value_outside _ hy]

variable (h₀ : 0 < ε) (hε : ε ≤ 1/10)

theorem down_mirror (h : 0+n ≤ m) (v : Jet (domain ε) m) :
    derivativeCLM (domain ε) m h (mirror h₀ hε v) =
      mirror h₀ hε (derivativeCLM (domain ε) m h v) := by
  apply value_injective h₀ hε
  change value 0 _ = value 0 _
  rw [down_value,mirror_value,mirror_value,down_value]

variable [CompactSpace T] (G : Grid) (K : ℝ≥0∞) (W : Weights T)
    (Y : C(T, Jet (domain ε) m))

theorem down_ell (h : 0+n ≤ m) (j : ℤ) (t : T) :
    coeff (ell G K W h₀ hε (down h Y)) j t =
      derivativeCLM (domain ε) m h (coeff (ell G K W h₀ hε Y) j t) := by
  by_cases hp : j = (G.N:ℤ)
  · subst j
    rw [coeff_positive,coeff_positive,down_apply]
  by_cases hn : j = -(G.N:ℤ)
  · subst j
    rw [coeff_negative,coeff_negative,dual_apply,dual_apply,down_apply,down_mirror]
  rw [coeff_else _ _ _ _ _ _ hp hn,coeff_else _ _ _ _ _ _ hp hn,
    zero_apply,zero_apply,map_zero]

theorem down_primitive (h : 0+n ≤ m) (j : ℤ) (t : T) :
    coeff (primitive G K W h₀ hε (down h Y)) j t =
      derivativeCLM (domain ε) m h (coeff (primitive G K W h₀ hε Y) j t) := by
  have e : (-Complex.I) • down h Y = down h ((-Complex.I) • Y) := by
    apply ContinuousMap.ext
    intro t
    rw [smul_apply,down_apply,down_apply,smul_apply,map_smul]
  rw [primitive,primitive,e]
  exact down_ell h₀ hε G K W _ h j t

end GsqgSingular.Carrier.Principal
