/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripPulse
public import GsqgSingular.CarrierTruncated
public import GsqgSingular.GraphLevelResponseDriven

@[expose] public section

/-!
# Carrier evolution on the closed physical time interval

The ratio ω / V.ω is retained in the general form. In the stationary
first frame the coefficient identity is the unscaled one.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open GraphLevel.ErrorMode
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {S α ε ω μ : ℝ} {m n p : ℕ} {ν : Measure ℝ} {V : Weights (Time.J S)}
    {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ}

def extend (h : 0 ≤ S) (r : C(Time.J S, ℝ)) (s : ℝ) := r (projIcc 0 S h s)

theorem extend_mem (h : 0 ≤ S) (r : C(Time.J S, ℝ)) (t : Time.J S) :
    extend h r t = r t := by
  rw [extend, projIcc_of_mem h t.property]

def Grows (h : 0 ≤ S) (a : ℝ) (r : C(Time.J S, ℝ)) : Prop :=
  ∀ t : Time.J S, HasDerivWithinAt (extend h r) (a * r t) (Time.J S) t

def exponential (S a r₀ : ℝ) : C(Time.J S, ℝ) where
  toFun t := r₀ * Real.exp (a * (t.val-S))
  continuous_toFun := by fun_prop

theorem grows_exponential (h : 0 ≤ S) (a r₀ : ℝ) :
    Grows h a (exponential S a r₀) := by
  intro t
  have he := (((hasDerivAt_id' t.val).sub_const S).const_mul a).exp.const_mul r₀
  refine (he.congr_deriv ?_).hasDerivWithinAt.congr_of_mem ?_ t.property
  · change _ = a * (r₀ * Real.exp (a * (t.val-S)))
    ring
  · intro s hs
    exact extend_mem h _ ⟨s,hs⟩

theorem exponential_bound {a r₀ : ℝ} (h₀ : 0 ≤ r₀) (ha : 0 ≤ a)
    (t : Time.J S) : |exponential S a r₀ t| ≤ r₀ := by
  change |r₀ * Real.exp (a * (t.val-S))| ≤ r₀
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right h₀ (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr t.property.2)))

variable {h : 0 ≤ S} {r : C(Time.J S, ℝ)}

theorem Grows.power {a : ℝ} (hr : Grows h a r) (t : Time.J S)
    {j : ℕ} (hj : 1 ≤ j) :
    HasDerivWithinAt (fun s => (extend h r s:ℂ)^j)
      ((r t:ℂ)^j * ((j*a:ℝ):ℂ)) (Time.J S) t := by
  refine ((hr t).ofReal_comp.fun_pow j).congr_deriv ?_
  have he : (r t:ℂ)^j = (r t:ℂ)^(j-1) * (r t:ℂ) := by
    rw [← pow_succ,Nat.sub_add_cancel hj]
  rw [extend_mem, he]
  push_cast
  ring

theorem harmonic_derivative (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hr : Grows h (ω*μ) r) (t : Time.J S) {j : ℕ} (hj : j ∈ Finset.Icc 1 p)
    (l : ℝ) (y : domain ε) :
    HasDerivWithinAt (fun a => harmonic Z (extend h r a) j l y)
      (↑(l*ω) * Complex.I * harmonic (bundle α ε ω φ p Z) (r t) j l y)
      (Time.J S) t := by
  unfold harmonic
  rw [Finset.mul_sum]
  apply HasDerivWithinAt.fun_sum
  intro k _
  by_cases hl : l = (k:ℝ)
  · subst l
    simp only [↓reduceIte]
    refine ((hr.power t (Finset.mem_Icc.mp hj).1).mul_const (Z j k y)).congr_deriv ?_
    rw [mul_assoc ((r t:ℂ)^j), s.coefficient_identity H hj k y.property, dx]
    push_cast
    ring
  · simp only [hl, ↓reduceIte, mul_zero]
    exact (hasDerivAt_const t.val (0:ℂ)).hasDerivWithinAt

theorem profile_derivative (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hr : Grows h (ω*μ) r) (t : Time.J S) (l : ℝ) (y : domain ε) :
    HasDerivWithinAt (fun a => profile Z (extend h r a) p l y)
      (↑(l*ω) * Complex.I * profile (bundle α ε ω φ p Z) (r t) p l y)
      (Time.J S) t := by
  unfold profile
  rw [Finset.mul_sum]
  apply HasDerivWithinAt.fun_sum
  exact fun _ hj => harmonic_derivative s H hr t hj l y

theorem scaledX_value (hn : n+1 ≤ m) (b : Strip V ν ε m) :
    ∀ᵐ l ∂ν, ∀ (t : Time.J S) (y : domain ε),
      value 0 (coeff (Time.scaledX hn b) l t) y =
        ↑(l*V.ω t) * Complex.I * value 0 (coeff b l t) y := by
  filter_upwards [diff_coeff (by omega : 0+n+1 ≤ m) b] with l hd t y
  rw [Time.scaledX, hd t, pow_one, value_inside _ y.property, value_inside _ y.property,
    map_smul, smul_apply, coord_derivativeCLM]
  rfl

/-- A coefficient-level primitive in the variable frame, including its
zero harmonic. This also covers a time-dependent horizontal rescaling. -/
theorem follows_of_primitive (hν : Integers ν) (hn : n+1 ≤ m)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hr : Grows h (ω*μ) r) (b : Strip V ν ε m)
    (hb : ∀ᵐ l ∂ν, ∀ (t : Time.J S) (y : domain ε),
      (V.ω t:ℂ) * value 0 (coeff b l t) y =
        (ω:ℂ) * profile (bundle α ε ω φ p Z) (r t) p l y) :
    Time.Follows h (wave V hν m s.regular r p) (Time.scaledX hn b) := by
  filter_upwards [coeff_wave V hν m s.regular r p, hb, scaledX_value hn b]
    with l hu hv hd t y
  have he := profile_derivative s H hr t l y
  rw [Time.read_mem, ← value_inside _ y.property, hd t y]
  refine (he.congr_deriv ?_).congr_of_mem ?_ t.property
  · calc
      _ = (l:ℂ) * Complex.I * ((ω:ℂ) * profile (bundle α ε ω φ p Z) (r t) p l y) := by
        rw [Complex.ofReal_mul]
        ring
      _ = _ := by rw [← hv t y, Complex.ofReal_mul]; ring
  · intro a ha
    let z : Time.J S := ⟨a,ha⟩
    change Time.read h y _ z = profile Z (extend h r z) p l y
    rw [Time.read_mem, ← value_inside _ y.property, hu z y, extend_mem]

theorem follows_bundle (hν : Integers ν) (hn : n+1 ≤ m)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hr : Grows h (ω*μ) r) (hω : ∀ t, V.ω t = ω) :
    Time.Follows h (wave V hν m s.regular r p)
      (Time.scaledX hn (wave V hν m (s.bundle_regular H) r p)) := by
  apply follows_of_primitive hν hn s H hr
  filter_upwards [coeff_wave V hν m (s.bundle_regular H) r p] with l hl t y
  rw [hl t y, hω t]

variable {D : KernelData ε m}

/-- The omitted part of the potential, with its mean retained. -/
def defect {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    {W : Weights T} (hν : Integers ν) (R : D.Response W ν)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ) (r : C(T, ℝ)) :=
  R.apply (wave W hν m s.regular r p) - wave W hν m (s.bundle_regular H) r p

theorem follows (hν : Integers ν) (hn : n+1 ≤ m) (R : D.Response V ν)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hr : Grows h (ω*μ) r) (hω : ∀ t, V.ω t = ω) :
    Time.Follows h (wave V hν m s.regular r p)
      (Time.scaledX hn (R.apply (wave V hν m s.regular r p) - defect hν R s H r)) := by
  rw [defect, sub_sub_cancel]
  exact follows_bundle hν hn s H hr hω

end GsqgSingular.Carrier.Lift
