/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevel
public import GsqgSingular.BandProfile

@[expose] public section

/-!
# The graph of the normalized frozen bump

Use the same bump as in the spectral calculations. The density is the
negative derivative of the frozen scalar. Its normalization and exactly
vanishing mass identify the primitive used in the graph lemma with that
scalar on the whole real line.
-/

noncomputable section

namespace GsqgSingular.GraphLevel

open Set Filter MeasureTheory
open scoped ContDiff

variable {e : ℝ} {φ p lam : ℝ → ℝ} {I : Set ℝ} {Z : Event → ℝ}

/-- The two moments and sign used to bound the scalar in the graph construction. -/
structure Normalized (e : ℝ) (p : ℝ → ℝ) : Prop where
  upper : ∀ y ∈ plus e, 0 ≤ p y
  mass : (∫ y in plus e, p y) = 1

/-- The signed density of the frozen pair of bands. -/
def signedDensity (φ : ℝ → ℝ) (y : ℝ) : ℝ := φ y ^ 2 - φ (-y) ^ 2

theorem signedDensity_odd (φ : ℝ → ℝ) (y : ℝ) :
    signedDensity φ (-y) = -signedDensity φ y := by
  simp [signedDensity]

theorem signedDensity_smooth (h : Band.Bump e φ) :
    ContDiff ℝ ∞ (signedDensity φ) :=
  (h.smooth.pow 2).sub ((h.smooth.comp contDiff_id.neg).pow 2)

theorem signedDensity_eq (h : Band.Bump e φ) (he : e ≤ 1/10) (y : ℝ) :
    signedDensity φ y = Real.sign y * Band.evenBump φ y ^ 2 := by
  have hd := (h.b_deriv y).unique (h.b_sign he y)
  unfold signedDensity
  linear_combination -hd

theorem signedDensity_support (h : Band.Bump e φ) (y : ℝ)
    (hy : y ∉ interior (plus e) ∪ interior (minus e)) : signedDensity φ y = 0 := by
  have hp : φ y = 0 := by
    by_contra hn
    obtain ⟨h₁,h₂⟩ := abs_lt.mp ((h.active y).mp hn)
    apply hy
    left
    rw [plus, interior_Icc]
    exact ⟨by linarith, by linarith⟩
  have hn : φ (-y) = 0 := by
    by_contra hn
    obtain ⟨h₁,h₂⟩ := abs_lt.mp ((h.active (-y)).mp hn)
    apply hy
    right
    rw [minus, interior_Icc]
    exact ⟨by linarith, by linarith⟩
  simp [signedDensity,hp,hn]

theorem normalized (h : Band.Bump e φ) (he : e ≤ 1/10) :
    Normalized e (signedDensity φ) := by
  have hm (y : ℝ) (hy : y ∈ plus e) : signedDensity φ y = φ y ^ 2 := by
    have hz := h.left_zero he (show -y ≤ 0 by linarith [show 1-e ≤ y from hy.1])
    simp [signedDensity,hz]
  constructor
  · exact fun y hy => (hm y hy).symm ▸ sq_nonneg _
  · rw [setIntegral_congr_fun (show MeasurableSet (plus e) from measurableSet_Icc)
      (show EqOn (signedDensity φ) (fun y => φ y ^ 2) (plus e) from fun y hy => hm y hy)]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, h.normalized]
    intro y hy
    have hz : φ y = 0 := by_contra fun h' => hy (h.support h')
    simp [hz]

/-- The sum assumption in (nl:level) implies both individual bounds.
Only the given closed bands are used. -/
theorem admissible_of_bump (h : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10)
    (hz : ContDiffOn ℝ 1 Z (shape I (bands e)))
    (hb : ∀ w ∈ shape I (bands e), |Z w| +
      ‖fderivWithin ℝ Z (shape I (bands e)) w ((0,0),1)‖ ≤ 1/16) :
    Admissible e I (signedDensity φ) Z :=
  ⟨he,he',(signedDensity_smooth h).continuous,signedDensity_odd φ,signedDensity_support h,hz,
    fun w hw => (le_add_of_nonneg_right (norm_nonneg _)).trans (hb w hw),
    fun w hw => (le_add_of_nonneg_left (abs_nonneg _)).trans (hb w hw)⟩

/-- Evaluate the tail of the signed density by comparing its derivative and
its value beyond the support with the corresponding frozen quantities. -/
theorem tail_signedDensity (h : Band.Bump e φ) (he : e ≤ 1/10) :
    tail (signedDensity φ) = Band.b φ := by
  have hp : Integrable (signedDensity φ) := h.integrable.sub h.integrable.comp_neg
  have hd (y : ℝ) : HasDerivAt (fun z => tail (signedDensity φ) z - Band.b φ z) 0 y := by
    have hs := (tail_deriv hp (signedDensity_smooth h).continuous y).sub (h.b_deriv y)
    simpa [signedDensity] using! hs
  have hz : tail (signedDensity φ) 2 = 0 := by
    unfold tail
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro z hz
    have hz' : 2 < z := hz
    have ha : φ z = 0 := by
      by_contra hn
      linarith [show z ≤ 1+e from (h.support hn).2]
    simp [signedDensity,ha,h.left_zero he (show -z ≤ 0 by linarith)]
  funext y
  have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) y 2
  rw [hz,h.outer_zero he (y := 2) (by norm_num; linarith),sub_zero] at hc
  exact sub_eq_zero.mp hc

theorem W_eq_b (h : Band.Bump e φ) (A : Admissible e I (signedDensity φ) Z)
    (hi : UniqueDiffOn ℝ I) {t y : ℝ} (ht : t ∈ I) (hy : y ∈ bands e) (X : ℝ) :
    W (signedDensity φ) lam Z ((t,X),y + Z ((t,lam t*X),y)) = Band.b φ y := by
  rw [W_on_graph A hi ht hy,tail_signedDensity h A.narrow]

/-- Read a graph or scalar on the physical plane at fixed time. -/
def slice (w : Event → ℝ) (t : ℝ) : Field := fun z => w ((t,z.1),z.2)

theorem slice_smooth {w : Event → ℝ} {n : ℕ∞ω}
    (hw : ContDiffOn ℝ n w (cylinder I)) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ n (slice w t) :=
  contDiffOn_univ.mp (hw.comp
    ((contDiffOn_const.prodMk contDiffOn_fst).prodMk contDiffOn_snd)
    (fun _ _ ↦ ⟨⟨ht,trivial⟩,trivial⟩))

theorem Admissible.slice_even (A : Admissible e I p Z) (hi : UniqueDiffOn ℝ I)
    {t : ℝ} (ht : t ∈ I)
    (hz : ∀ x, ∀ y ∈ bands e, Z ((t,-x),-y) = -Z ((t,x),y)) :
    Function.Even (slice (W p lam Z) t) :=
  fun z => A.W_even hi ht z.1 z.2 hz

/-- Literal integral over E, independent of the values assigned to Z elsewhere. -/
theorem Admissible.profile_formula (A : Admissible e I p Z) (t X Y : ℝ) :
    W p lam Z ((t,X),Y) =
    ∫ y in bands e, {y | Y < y + Z ((t,lam t * X),y)}.indicator p y := by
  rw [W_eq_profile,profile]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  simp [indicator,A.support_bands hy]

end GsqgSingular.GraphLevel
