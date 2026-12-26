/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripLinear

@[expose] public section

/-!
# The three terms in the moving source

At the frozen scale the nonlinear Taylor sum minus the omitted tail is
exactly the finite nonlinear primitive. The same coefficients are valid
with arbitrary time weights and arbitrary horizontal scale.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {α ε ω μ : ℝ} {m p : ℕ} {ν : Measure ℝ} {V W : Weights T}
    {U X Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ} {D : KernelData ε m}

theorem coeff_ext {u : Strip V ν ε m} {v : Strip W ν ε m} (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (e : ∀ᵐ l ∂ν, ∀ (t : T) (y : domain ε),
      value 0 (coeff u l t) y = value 0 (coeff v l t) y) : coeff u =ᵐ[ν] coeff v := by
  filter_upwards [e] with l hl
  apply ContinuousMap.ext
  intro t
  obtain ⟨hp,hd⟩ := domain_geometry h₀ hε
  apply coord_zero_injective (domain ε) m hp hd
  apply ContinuousMap.ext
  intro y
  rw [← value_inside _ y.property,← value_inside _ y.property,hl t y]

theorem add_profile (X U : Coeff) (r : ℝ) (p : ℕ) (l y : ℝ) :
    profile (X+U) r p l y = profile X r p l y + profile U r p l y := by
  unfold profile
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold harmonic
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp [mul_add]

theorem add_wave (W : Weights T) (hν : Integers ν) (m : ℕ)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hX : ∀ j k, Regular ε (X j k)) (hU : ∀ j k, Regular ε (U j k))
    (hZ : ∀ j k, Regular ε (Z j k)) (e : Z = X + U)
    (r : C(T, ℝ)) (d : ℕ) :
    wave W hν m hZ r d = wave W hν m hX r d + wave W hν m hU r d := by
  apply eq_of_coeff_ae
  apply coeff_ext h₀ hε
  filter_upwards [coeff_wave W hν m hZ r d,coeff_wave W hν m hX r d,
    coeff_wave W hν m hU r d,coeff_add (wave W hν m hX r d) (wave W hν m hU r d)]
    with l hz hx hu he t y
  rw [hz t y,he,Pi.add_apply,add_apply,value_add,Pi.add_apply,hx t y,hu t y,e,add_profile]


theorem wave_transfer (V W : Weights T) (hν : Integers ν) (m : ℕ)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hZ : ∀ j k, Regular ε (Z j k)) (r : C(T, ℝ)) (d : ℕ) :
    coeff (wave V hν m hZ r d) =ᵐ[ν] coeff (wave W hν m hZ r d) := by
  apply coeff_ext h₀ hε
  filter_upwards [coeff_wave V hν m hZ r d,coeff_wave W hν m hZ r d] with l hu hv t y
  rw [hu t y,hv t y]

theorem tail_transfer (V W : Weights T) (hν : Integers ν) (m : ℕ)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (hZ : ∀ j k, Regular ε (Z j k)) (r : C(T, ℝ)) (d : ℕ) :
    coeff (tail V hν m hZ r d) =ᵐ[ν] coeff (tail W hν m hZ r d) :=
  (coeff_sub _ _).trans (((wave_transfer V W hν m h₀ hε hZ r d).sub
    (wave_transfer V W hν m h₀ hε hZ r 1)).trans (coeff_sub _ _).symm)

theorem potential_one (W : Weights T) (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ) (r : C(T, ℝ)) :
    wave W hν m (s.potential H) r 1 = 0 := by
  apply eq_of_coeff_ae
  refine Filter.EventuallyEq.trans ?_ coeff_zero.symm
  filter_upwards [coeff_wave W hν m (s.potential H) r 1] with l hv
  apply zero_of_values H.small H.upper
  intro t y
  rw [hv t y]
  simp [profile,harmonic,form_low (by decide : 1 < 2)]

theorem bundle_tail (W : Weights T) (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ) (r : C(T, ℝ)) :
    tail W hν m (s.bundle_regular H) r p =
      tail W hν m (s.line_regular H) r p + wave W hν m (s.potential H) r p := by
  have ha := add_wave W hν m H.small H.upper (s.line_regular H) (s.potential H)
    (s.bundle_regular H) rfl r
  rw [tail,tail,ha p,ha 1,potential_one W hν m s H r]
  abel


section
variable [FirstCountableTopology T] (hν : Integers ν) (A : D.Response W ν)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hα : D.α = α) (hc : D.c = GraphKernel.greenConstant α)
    (hχ : D.χ = fun _ => 1) (hq : D.q = fun y => (GraphLevel.signedDensity φ y : ℂ))
    (hω : ∀ t, W.ω t = ω) (r : C(T, ℝ))

include hα hc hχ hq hω

theorem frozen_tail :
    A.L (tail W hν m s.regular r p) = tail W hν m (s.line_regular H) r p := by
  rw [tail,tail,map_sub,linear_wave hν A s H hα hc hχ hq hω,
    linear_wave hν A s H hα hc hχ hq hω]

theorem nonlinear_tail :
    A.p.sum (wave W hν m s.regular r p) - defect hν A s H r =
      wave W hν m (s.potential H) r p := by
  have ht := split_tail hν A s H hα hc hχ hq hω r
  rw [bundle_tail W hν m s H r,frozen_tail hν A s H hα hc hχ hq hω r] at ht
  exact (add_left_cancel ht).symm

theorem transferred (V : Weights T) :
    coeff (tail V hν m (s.line_regular H) r p) =ᵐ[ν]
      coeff (A.L (tail W hν m s.regular r p)) ∧
    coeff (wave V hν m (s.potential H) r p) =ᵐ[ν]
      coeff (A.p.sum (wave W hν m s.regular r p) - defect hν A s H r) := by
  rw [frozen_tail hν A s H hα hc hχ hq hω r,nonlinear_tail hν A s H hα hc hχ hq hω r]
  exact ⟨tail_transfer V W hν m H.small H.upper _ _ _,
    wave_transfer V W hν m H.small H.upper _ _ _⟩

end

end GsqgSingular.Carrier.Lift
