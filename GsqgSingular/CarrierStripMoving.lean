/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripClock

@[expose] public section

/-!
# The moving-clock carrier tail

The frequency ω used to build the coefficient table stays fixed.
At horizontal scale λ(t) ≥ ω its primitive acquires the bounded
multiplier ω/λ(t). The zero mode is retained in this formula.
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
    {S α ε ω μ : ℝ} {m n p d : ℕ} {ν : Measure ℝ}
    {V : Weights (Time.J S)} {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    {h : 0 ≤ S} {r : C(Time.J S, ℝ)}

def ratio (W : Weights T) (ω : ℝ) : C(T, ℂ) :=
  ⟨fun t => ↑(ω / W.ω t),Complex.continuous_ofReal.comp
    (continuous_const.div W.ω.continuous fun t => (W.ω_pos t).ne')⟩

omit [CompactSpace T] in
theorem ratio_bound (W : Weights T) (h₀ : 0 ≤ ω) (hω : ∀ t, ω ≤ W.ω t) (t : T) :
    ‖ratio W ω t‖ ≤ 1 := by
  change ‖((ω / W.ω t:ℝ):ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_of_nonneg (div_nonneg h₀ (W.ω_pos t).le)]
  exact (div_le_one (W.ω_pos t)).mpr (hω t)

omit [CompactSpace T] in
theorem ratio_cancel (W : Weights T) (ω : ℝ) (t : T) :
    (W.ω t:ℂ) * ratio W ω t = (ω:ℂ) := by
  change (W.ω t:ℂ) * ↑(ω / W.ω t) = (ω:ℂ)
  rw [← Complex.ofReal_mul,mul_div_cancel₀ _ (W.ω_pos t).ne']

def ratioSymbol (W : Weights T) (ω ε : ℝ) (m : ℕ) :
    C(T, Jet (domain ε) m) →ₗ[ℂ] C(T, Jet (domain ε) m) where
  toFun u := ⟨fun t => ratio W ω t • u t,(ratio W ω).continuous.smul u.continuous⟩
  map_add' u v := ContinuousMap.ext fun t => smul_add (ratio W ω t) (u t) (v t)
  map_smul' c u := ContinuousMap.ext fun t => smul_comm (ratio W ω t) c (u t)

omit [CompactSpace T] in
theorem ratioSymbol_apply (W : Weights T) (ω : ℝ) (u : C(T, Jet (domain ε) m)) (t : T) :
    ratioSymbol W ω ε m u t = ratio W ω t • u t := rfl

def clock (W : Weights T) (ε : ℝ) (m : ℕ) (h₀ : 0 ≤ ω) (hω : ∀ t, ω ≤ W.ω t) :
    Multiplier W W (domain ε) m m where
  act _ := ratioSymbol W ω ε m
  continuous := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp only [ratioSymbol_apply]
    exact ((ratio W ω).continuous.comp continuous_snd).smul
      (continuous_fst.snd.eval continuous_snd)
  bound k u := by
    refine W.envelope_le _ _ (W.envelope_nonneg _ _) fun t => ?_
    refine le_trans ?_ (W.le_envelope k u t)
    apply mul_le_mul_of_nonneg_left _ (W.factor_pos _ _).le
    rw [ratioSymbol_apply,A_smul]
    exact mul_le_of_le_one_left (A_nonneg (W.ω_pos t).le _ _) (ratio_bound W h₀ hω t)

theorem clock_coeff {W : Weights T} (h₀ : 0 ≤ ω) (hω : ∀ t, ω ≤ W.ω t)
    (u : Strip W ν ε m) :
    ∀ᵐ l ∂ν, ∀ t : T, coeff ((clock W ε m h₀ hω).map ν u) l t =
      ratio W ω t • coeff u l t := by
  filter_upwards [(clock W ε m h₀ hω).map_coeff u] with l hl t
  rw [hl]
  rfl

theorem follows_sub {u u' : Strip V ν ε m} {v v' : Strip V ν ε n}
    (hu : Time.Follows h u v) (hu' : Time.Follows h u' v') :
    Time.Follows h (u-u') (v-v') := by
  filter_upwards [hu,hu',coeff_sub u u',coeff_sub v v'] with k h₁ h₂ h₃ h₄
  rw [Time.derivative_iff,h₃,h₄,Pi.sub_apply,Pi.sub_apply]
  intro t y
  rw [map_sub,map_sub,(Time.derivative_iff _ _ _).mp h₁ t y,
    (Time.derivative_iff _ _ _).mp h₂ t y]

theorem prefix_derivative (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hd : d ≤ p) (hr : Grows h (ω*μ) r) (t : Time.J S) (l : ℝ) (y : domain ε) :
    HasDerivWithinAt (fun a => profile Z (extend h r a) d l y)
      (↑(l*ω) * Complex.I * profile (bundle α ε ω φ p Z) (r t) d l y)
      (Time.J S) t := by
  unfold profile
  rw [Finset.mul_sum]
  apply HasDerivWithinAt.fun_sum
  intro j hj
  obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
  exact harmonic_derivative s H hr t (Finset.mem_Icc.mpr ⟨hj,hj'.trans hd⟩) l y


theorem moving_prefix (hν : Integers ν) (hn : n+1 ≤ m)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hd : d ≤ p) (hr : Grows h (ω*μ) r) (hω : ∀ t, ω ≤ V.ω t) :
    Time.Follows h (wave V hν m s.regular r d)
      (Time.scaledX hn ((clock V ε m H.scale hω).map ν
        (wave V hν m (s.bundle_regular H) r d))) := by
  let w := wave V hν m (s.bundle_regular H) r d
  let c := (clock V ε m H.scale hω).map ν w
  filter_upwards [coeff_wave V hν m s.regular r d,
    coeff_wave V hν m (s.bundle_regular H) r d,
    clock_coeff H.scale hω w,scaledX_value hn c] with l hu hv hc hd' t y
  have he := prefix_derivative s H hd hr t l y
  rw [Time.read_mem,← value_inside _ y.property,hd' t y]
  refine (he.congr_deriv ?_).congr_of_mem ?_ t.property
  · change _ = _ * value 0 (coeff ((clock V ε m H.scale hω).map ν w) l t) y
    rw [hc t,value_smul,Pi.smul_apply,smul_eq_mul]
    dsimp only [w]
    rw [hv t y,Complex.ofReal_mul,Complex.ofReal_mul]
    calc
      _ = (l:ℂ) * Complex.I * ((V.ω t:ℂ) * ratio V ω t) *
          profile (bundle α ε ω φ p Z) (r t) d l y := by rw [ratio_cancel]; ring
      _ = _ := by ring
  · intro a ha
    let z : Time.J S := ⟨a,ha⟩
    change Time.read h y _ z = profile Z (extend h r z) d l y
    rw [Time.read_mem, ← value_inside _ y.property, hu z y, extend_mem]

def tail (W : Weights T) (hν : Integers ν) (m : ℕ)
    (hZ : ∀ j k, Regular ε (Z j k)) (r : C(T, ℝ)) (p : ℕ) :=
  wave W hν m hZ r p - wave W hν m hZ r 1

/-- The inhomogeneity for ζ₂ in the moving frame. It includes both its
linear frozen response and the truncated nonlinear potential. -/
def movingPrimitive (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hω : ∀ t, ω ≤ V.ω t) (r : C(Time.J S, ℝ)) :=
  (clock V ε m H.scale hω).map ν (tail V hν m (s.bundle_regular H) r p)

theorem moving_tail (hν : Integers ν) (hn : n+1 ≤ m)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hp : 1 ≤ p) (hr : Grows h (ω*μ) r) (hω : ∀ t, ω ≤ V.ω t) :
    Time.Follows h (tail V hν m s.regular r p)
      (Time.scaledX hn (movingPrimitive hν m s H hω r)) := by
  have ha := moving_prefix hν hn s H (le_refl p) hr hω
  have hb := moving_prefix hν hn s H hp hr hω
  unfold movingPrimitive tail
  rw [map_sub,Time.scaledX,map_sub]
  exact follows_sub ha hb

theorem movingPrimitive_norm (hν : Integers ν) (m : ℕ)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (hω : ∀ t, ω ≤ V.ω t) (r : C(Time.J S, ℝ)) :
    ‖movingPrimitive hν m s H hω r‖ ≤ ‖tail V hν m (s.bundle_regular H) r p‖ :=
  (clock V ε m H.scale hω).norm_le _

end GsqgSingular.Carrier.Lift
