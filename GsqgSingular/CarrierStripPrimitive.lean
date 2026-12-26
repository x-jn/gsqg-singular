/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripMoving
public import GsqgSingular.CarrierStripPhysical

@[expose] public section

/-!
# Space and time derivatives of the carrier primitive

The primitive on each degree includes the horizontal mean. This makes
its time derivative exactly the truncated potential, including the mean.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open GraphLevel.ErrorMode
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {S α ε ω μ : ℝ} {m p d j : ℕ} {ν : Measure ℝ}
    {V : Weights (Time.J S)} {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    {h : 0 ≤ S} {r : C(Time.J S, ℝ)}

section
variable (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hω : 0 < ω) (hμ : 0 < μ)
include s H hω hμ

theorem primitive_coeff (hj : j ∈ Finset.Icc 1 p) (k : ℤ) {y : ℝ}
    (hy : y ∈ domain ε) :
    (k:ℂ) * Complex.I * prim α ε ω μ φ p Z j k y = Z j k y := by
  have hj' : 0 < j := (Finset.mem_Icc.mp hj).1
  have he := s.coefficient_identity H hj k hy
  have hp := primitive_rate (α := α) (ε := ε) (φ := φ) (p := p) (Z := Z) hω hμ hj' k y
  have hn : ((j * (ω*μ) : ℝ):ℂ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  rw [he,dx,mul_left_comm _ ((k:ℂ) * Complex.I),hp]
  ring

theorem primitive_profile (hd : d ≤ p) (b l : ℝ) (y : domain ε) :
    (l:ℂ) * Complex.I * profile (prim α ε ω μ φ p Z) b d l y = profile Z b d l y := by
  rw [profile,profile,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [harmonic,harmonic,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨ha,ha'⟩ := Finset.mem_Icc.mp ha
  by_cases hl : l = (k:ℝ)
  · subst l
    simp only [↓reduceIte,Complex.ofReal_intCast]
    rw [mul_left_comm,primitive_coeff s H hω hμ
      (Finset.mem_Icc.mpr ⟨ha,ha'.trans hd⟩) k y.property]
  · simp [hl]

theorem primitive_x (W : Weights T) (hν : Integers ν) (m : ℕ) (r : C(T, ℝ)) (hd : d ≤ p) :
    ∀ᵐ (l : ℝ) ∂ν, ∀ t, ((l:ℂ)*Complex.I) • coeff (wave W hν m (s.prim_regular H) r d) l t =
      coeff (wave W hν m s.regular r d) l t := by
  filter_upwards [coeff_wave W hν m (s.prim_regular H) r d,coeff_wave W hν m s.regular r d]
    with l hp hz t
  obtain ⟨ha,hb⟩ := domain_geometry H.small H.upper
  apply coord_zero_injective (domain ε) m ha hb
  apply ContinuousMap.ext
  intro y
  rw [← value_inside _ y.property,← value_inside _ y.property,
    value_smul,Pi.smul_apply,smul_eq_mul,hp t y,hz t y]
  exact primitive_profile s H hω hμ hd _ _ _

theorem primitive_physical (W : Weights T) (hν : Integers ν) (m : ℕ)
    (r : C(T, ℝ)) (hd : d ≤ p) (t : T) (x : ℝ) (y : domain ε) :
    HasDerivAt (fun z => sample W ν m t z y (wave W hν m (s.prim_regular H) r d))
      (sample W ν m t x y (wave W hν m s.regular r d)) x := by
  simp only [sample_wave,polynomial]
  apply HasDerivAt.fun_sum
  intro j hj
  obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
  exact (s.primitive_derivative H hω hμ (Finset.mem_Icc.mpr ⟨hj,hj'.trans hd⟩)
    x y.property).const_mul _


omit s H in
theorem primitive_profile_rate (hr : Grows h (ω*μ) r) (d : ℕ)
    (t : Time.J S) (l : ℝ) (y : domain ε) :
    HasDerivWithinAt (fun a => profile (prim α ε ω μ φ p Z) (extend h r a) d l y)
      ((ω:ℂ) * profile (bundle α ε ω φ p Z) (r t) d l y)
      (Time.J S) t := by
  unfold profile
  rw [Finset.mul_sum]
  apply HasDerivWithinAt.fun_sum
  intro j hj
  unfold harmonic
  rw [Finset.mul_sum]
  apply HasDerivWithinAt.fun_sum
  intro k _
  have hj' := (Finset.mem_Icc.mp hj).1
  by_cases hl : l = (k:ℝ)
  · subst l
    simp only [↓reduceIte]
    refine ((hr.power t hj').mul_const (prim α ε ω μ φ p Z j k y)).congr_deriv ?_
    rw [mul_assoc ((r t:ℂ)^j),primitive_rate hω hμ hj',mul_left_comm]
  · simp only [hl,↓reduceIte,mul_zero]
    exact (hasDerivAt_const t.val (0:ℂ)).hasDerivWithinAt

theorem primitive_follows (V : Weights (Time.J S)) (hν : Integers ν) (m : ℕ)
    (hr : Grows h (ω*μ) r) (d : ℕ) :
    Time.Follows h (wave V hν m (s.prim_regular H) r d)
      ((ω:ℂ) • wave V hν m (s.bundle_regular H) r d) := by
  filter_upwards [coeff_wave V hν m (s.prim_regular H) r d,
    coeff_wave V hν m (s.bundle_regular H) r d,
    coeff_smul (ω:ℂ) (wave V hν m (s.bundle_regular H) r d)]
    with l hu hv hc t y
  rw [Time.read_mem,← value_inside _ y.property,hc,Pi.smul_apply,smul_apply,
    value_smul,Pi.smul_apply,smul_eq_mul,hv t y]
  refine (primitive_profile_rate (α := α) (φ := φ) (p := p) (Z := Z) hω hμ hr d t l y).congr_of_mem ?_ t.property
  intro a ha
  let z : Time.J S := ⟨a,ha⟩
  change Time.read h y _ z = profile (prim α ε ω μ φ p Z) (extend h r z) d l y
  rw [Time.read_mem,← value_inside _ y.property,hu z y,extend_mem]

theorem primitive_tail_follows (V : Weights (Time.J S)) (hν : Integers ν) (m : ℕ)
    (hr : Grows h (ω*μ) r) :
    Time.Follows h (tail V hν m (s.prim_regular H) r p)
      ((ω:ℂ) • tail V hν m (s.bundle_regular H) r p) := by
  rw [tail,tail,smul_sub]
  exact follows_sub (primitive_follows s H hω hμ V hν m hr p)
    (primitive_follows s H hω hμ V hν m hr 1)

end

end GsqgSingular.Carrier.Lift
