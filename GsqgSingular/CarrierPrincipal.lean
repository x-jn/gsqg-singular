/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierSize
public import GsqgSingular.YoungStripProduct
public import GsqgSingular.Horizontal.LatticeReal
public import GsqgSingular.LateGraphPrimitive
public import GsqgSingular.WeightedStepResponse

@[expose] public section

/-!
# The moving principal pair and its horizontal primitive

On the grid of period 2πN the principal frequency is one, so its two
indices are N and −N. The primitive has zero constant coefficient.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
namespace GsqgSingular.Carrier.Principal
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open scoped ComplexConjugate ENNReal

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {m : ℕ} {ε : ℝ}

def mirror (_h₀ : 0 < ε) (_hε : ε ≤ 1/10) (u : Jet (domain ε) m) :
    Jet (domain ε) m := WeightedStep.barJet u

variable (h₀ : 0 < ε) (hε : ε ≤ 1/10)

theorem mirror_value (u : Jet (domain ε) m) :
    value 0 (mirror h₀ hε u) = fun y => conj (value 0 u y) :=
  funext (WeightedStep.value_bar 0 u)

theorem mirror_sub (u v : Jet (domain ε) m) :
    mirror h₀ hε (u - v) = mirror h₀ hε u - mirror h₀ hε v :=
  WeightedStep.barJet_sub u v

theorem mirror_smul (c : ℂ) (u : Jet (domain ε) m) :
    mirror h₀ hε (c • u) = conj c • mirror h₀ hε u :=
  WeightedStep.barJet_smul c u

theorem mirror_norm (u : Jet (domain ε) m) : ‖mirror h₀ hε u‖ = ‖u‖ :=
  WeightedStep.bar_norm u

theorem mirror_isometry :
    Isometry (mirror (m := m) h₀ hε) := by
  apply Isometry.of_dist_eq
  intro u v
  rw [dist_eq_norm, dist_eq_norm, ← mirror_sub, mirror_norm]

def dual (U : C(T, Jet (domain ε) m)) : C(T, Jet (domain ε) m) :=
  ⟨fun t => mirror h₀ hε (U t), (mirror_isometry h₀ hε).continuous.comp U.continuous⟩

omit [CompactSpace T] in
theorem dual_apply (U : C(T, Jet (domain ε) m)) (t : T) :
    dual h₀ hε U t = mirror h₀ hε (U t) := rfl

omit [CompactSpace T] in
theorem dual_sub (U V : C(T, Jet (domain ε) m)) :
    dual h₀ hε (U - V) = dual h₀ hε U - dual h₀ hε V :=
  ContinuousMap.ext fun _ => mirror_sub h₀ hε _ _

omit [CompactSpace T] in
theorem dual_smul (c : ℂ) (U : C(T, Jet (domain ε) m)) :
    dual h₀ hε (c • U) = conj c • dual h₀ hε U :=
  ContinuousMap.ext fun _ => mirror_smul h₀ hε c _


section definition
variable (G : Grid) (K : ℝ≥0∞) (W : Weights T)

def ell (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (U : C(T, Jet (domain ε) m)) : Space G K W (domain ε) m :=
  place G K W (G.N:ℤ) U + place G K W (-(G.N:ℤ)) (dual h₀ hε U)

def primitive (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (U : C(T, Jet (domain ε) m)) : Space G K W (domain ε) m :=
  ell G K W h₀ hε ((-Complex.I) • U)

theorem freq_one : G.freq (G.N:ℤ) = 1 := by simpa using G.harmonic 1

theorem freq_distinct : (G.N:ℤ) ≠ -(G.N:ℤ) := by
  have := G.positive
  omega

end definition

variable (G : Grid) (K : ℝ≥0∞) (W : Weights T)
    (U V : C(T, Jet (domain ε) m))

theorem ell_sub :
    ell G K W h₀ hε (U - V) = ell G K W h₀ hε U - ell G K W h₀ hε V := by
  rw [ell, dual_sub, map_sub, map_sub, ell, ell]
  abel

theorem coeff_ell (j : ℤ) :
    coeff (ell G K W h₀ hε U) j =
      (if j = (G.N:ℤ) then U else 0) + (if j = -(G.N:ℤ) then dual h₀ hε U else 0) := by
  rw [ell, coeff, map_add]
  exact congrArg₂ (· + ·) (coeff_place ..) (coeff_place ..)


theorem coeff_positive : coeff (ell G K W h₀ hε U) (G.N:ℤ) = U := by
  rw [coeff_ell, ite_eq_left rfl, ite_eq_right (freq_distinct G), add_zero]

theorem coeff_negative : coeff (ell G K W h₀ hε U) (-(G.N:ℤ)) = dual h₀ hε U := by
  rw [coeff_ell, ite_eq_right (freq_distinct G).symm, ite_eq_left rfl, zero_add]

theorem coeff_else {j : ℤ} (hp : j ≠ (G.N:ℤ)) (hn : j ≠ -(G.N:ℤ)) :
    coeff (ell G K W h₀ hε U) j = 0 := by
  rw [coeff_ell, ite_eq_right hp, ite_eq_right hn, add_zero]

theorem hermitian : Hermitian (ell G K W h₀ hε U) := by
  intro j t y
  by_cases hp : j = (G.N:ℤ)
  · subst j
    rw [coeff_negative, coeff_positive, dual_apply, mirror_value]
  by_cases hn : j = -(G.N:ℤ)
  · subst j
    rw [neg_neg, coeff_positive, coeff_negative, dual_apply, mirror_value, starRingEnd_self_apply]
  rw [coeff_else h₀ hε G K W U (j := -j) (by omega) (by omega), coeff_else h₀ hε G K W U hp hn]
  simp [value_zero]

theorem primitive_hermitian : Hermitian (primitive G K W h₀ hε U) :=
  hermitian h₀ hε G K W _


theorem symbol_primitive (j : ℤ) :
    LateGraph.symbol (G.freq j) • coeff (primitive G K W h₀ hε U) j =
      coeff (ell G K W h₀ hε U) j := by
  unfold primitive
  by_cases hp : j = (G.N:ℤ)
  · subst j
    rw [coeff_positive, coeff_positive, freq_one, smul_smul]
    simp [LateGraph.symbol]
  by_cases hn : j = -(G.N:ℤ)
  · subst j
    rw [coeff_negative, coeff_negative, dual_smul, Grid.freq_neg, freq_one, smul_smul]
    simp [LateGraph.symbol]
  rw [coeff_else h₀ hε G K W _ hp hn, coeff_else h₀ hε G K W _ hp hn]
  apply ContinuousMap.ext
  intro t
  change LateGraph.symbol (G.freq j) • (0 : Jet (domain ε) m) = 0
  exact smul_zero _

theorem eval_ell (x : ℝ) (t : T) (y : domain ε) :
    YoungStrip.eval G K W m x t y (ell G K W h₀ hε U) =
      Capped.phase G (G.N:ℤ) x * value 0 (U t) y +
        Capped.phase G (-(G.N:ℤ)) x * conj (value 0 (U t) y) := by
  rw [YoungStrip.eval, ContinuousLinearMap.comp_apply, ell, map_add,
    synth_place, synth_place, map_add, map_smul, map_smul, coordCLM_apply,
    coordCLM_apply, ← value_inside _ y.property, ← value_inside _ y.property,
    dual_apply, mirror_value]
  rfl


theorem phase_derivative (j : ℤ) (x : ℝ) :
    HasDerivAt (Capped.phase G j)
      (Capped.phase G j x * ((G.freq j:ℂ) * Complex.I)) x := by
  have hd : HasDerivAt (fun z : ℝ => G.freq j * z) (G.freq j) x := by
    simpa using (hasDerivAt_id' x).const_mul (G.freq j)
  refine (hd.ofReal_comp.mul_const Complex.I).cexp.congr_deriv ?_
  unfold Capped.phase
  ring

theorem primitive_derivative (x : ℝ) (t : T) (y : domain ε) :
    HasDerivAt (fun X => YoungStrip.eval G K W m X t y (primitive G K W h₀ hε U))
      (YoungStrip.eval G K W m x t y (ell G K W h₀ hε U)) x := by
  simp only [primitive, eval_ell]
  refine (((phase_derivative G (G.N:ℤ) x).mul_const _).add
    ((phase_derivative G (-(G.N:ℤ)) x).mul_const _)).congr_deriv ?_
  simp only [Grid.freq_neg, freq_one, Complex.ofReal_neg, Complex.ofReal_one,
    smul_apply, value_smul, Pi.smul_apply, smul_eq_mul,
    map_mul, map_neg, Complex.conj_I, neg_neg]
  ring_nf
  simp [Complex.I_sq]

end GsqgSingular.Carrier.Principal
