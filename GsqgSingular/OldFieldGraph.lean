/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldPlaneWave
public import GsqgSingular.FirstProfileTaylor
public import GsqgSingular.GraphLevelProfile

@[expose] public section

/-!
# The actual signed-layer formula for the Taylor remainder

Compare the displaced column with the single harmonic before taking
its Taylor expansion. The Lipschitz bound is required only for the
fixed leading mode. The remaining graph displacement is measured
pointwise on the two original bands, without differentiating it.
-/

noncomputable section
open Set MeasureTheory Filter
namespace GsqgSingular.OldField
open GraphLevel FirstProfile

variable {e κ A B K D E r L : ℝ} {p a b φ : ℝ → ℝ} {Z : Point → ℝ}

def strip (φ : ℝ → ℝ) (z : Point) := Band.b φ z.2

def displaced (p : ℝ → ℝ) (Z : Point → ℝ) (z : Point) :=
  column p (fun y => Z (z.1,y)) z.2

theorem graph_eq (p lam : ℝ → ℝ) (Z : Event → ℝ) (t : ℝ) :
    slice (GraphLevel.W p lam Z) t = displaced p (fun z => Z ((t,lam t*z.1),z.2)) := by
  funext z
  exact W_eq_profile p lam Z t z.1 z.2

theorem zero_column (hp : Band.Bump e φ) (he : e ≤ 1/10) (y : ℝ) :
    profile (signedDensity φ) id y = Band.b φ y := by
  change (∫ z, (Ioi y).indicator (signedDensity φ) z) = _
  rw [integral_indicator measurableSet_Ioi,← tail_signedDensity hp he]
  rfl

theorem strip_shear (hp : Band.Bump e φ) (he : e ≤ 1/10) : Shear 1 (strip φ) := by
  refine ⟨⟨hp.b_smooth.continuous.measurable.comp measurable_snd,?_⟩,
    fun z => Band.b_even φ z.2, fun _ _ hz => congrArg (Band.b φ) hz⟩
  intro z
  rw [strip,← tail_signedDensity hp he,tail]
  have hu : (∫ y in Ioi z.2, φ y^2) ≤ 1 :=
    (setIntegral_le_integral hp.integrable
      (Eventually.of_forall fun y => sq_nonneg _)).trans_eq hp.normalized
  have hv : (∫ y in Ioi z.2, φ (-y)^2) ≤ 1 := by
    refine (setIntegral_le_integral hp.integrable.comp_neg
      (Eventually.of_forall fun y => sq_nonneg _)).trans_eq ?_
    rw [integral_neg_eq_self (fun y => φ y^2) volume,hp.normalized]
  have hu' : 0 ≤ ∫ y in Ioi z.2, φ y^2 := integral_nonneg fun _ => sq_nonneg _
  have hv' : 0 ≤ ∫ y in Ioi z.2, φ (-y)^2 := integral_nonneg fun _ => sq_nonneg _
  unfold signedDensity
  rw [integral_sub hp.integrable.integrableOn hp.integrable.comp_neg.integrableOn]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem mode_weighted (p a b : ℝ → ℝ) (κ : ℝ) (z : Point) :
    mode κ (p*a) (p*b) z = p z.2 * mode κ a b z := by
  simp only [mode,Pi.mul_apply]
  ring

/-- The first displacement mode is odd. The signed density converts
it to an even scalar mode. Its values off the density support are
immaterial. -/
theorem weighted_harmonic (hp : Measurable p) (hp' : ∀ y, p (-y) = -p y)
    (ha : Measurable a) (hb : Measurable b)
    (ha' : ∀ y, a (-y) = -a y) (hb' : ∀ y, b (-y) = b y)
    (hB : ∀ y, |p y| ≤ B) (hA : 0 ≤ A)
    (h : ∀ y, p y ≠ 0 → |a y|+|b y| ≤ A) (κ : ℝ) :
    Harmonic (B*A) κ (mode κ (p*a) (p*b)) := by
  refine harmonic_mode (hp.mul ha) (hp.mul hb) (fun y => ?_) (fun y => ?_) (fun y => ?_) κ
  · simp [hp',ha']
  · simp [hp',hb']
  · rw [Pi.mul_apply,Pi.mul_apply,abs_mul,abs_mul,← mul_add]
    by_cases hy : p y = 0
    · rw [hy,abs_zero,zero_mul]
      exact mul_nonneg ((abs_nonneg _).trans (hB y)) hA
    exact mul_le_mul (hB y) (h y hy) (by positivity) ((abs_nonneg _).trans (hB y))

theorem mode_size (a b : ℝ → ℝ) (κ X y : ℝ) : |mode κ a b (X,y)| ≤ |a y|+|b y| := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))

theorem mode_lip (a b : ℝ → ℝ) (κ X y u : ℝ) :
    |mode κ a b (X,y) - mode κ a b (X,u)| ≤ |a y-a u|+|b y-b u| := by
  rw [show mode κ a b (X,y) - mode κ a b (X,u) =
    mode κ (fun z => a z-a u) (fun z => b z-b u) (X,y) by simp only [mode]; ring]
  exact mode_size _ _ _ _ _

theorem graph_taylor (hp : Integrable p) (ha : Measurable a) (hb : Measurable b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hr : 0 ≤ r) (hk : r*K ≤ 1/2)
    (hval : ∀ y, |p y| ≤ B) (hl : ∀ y z, |p y-p z| ≤ D*|y-z|)
    (hm : ∀ y, p y ≠ 0 → |a y|+|b y| ≤ A)
    (hm' : ∀ y z, p y ≠ 0 → p z ≠ 0 → |a y-a z|+|b y-b z| ≤ K*|y-z|)
    (x : Point)
    (hi : Integrable ({y | x.2 < y + Z (x.1,y)}.indicator p))
    (he : ∀ y, p y ≠ 0 → |Z (x.1,y)-r*mode κ a b (x.1,y)| ≤ E) :
    |displaced p Z x - profile p id x.2 - r*mode κ (p*a) (p*b) x| ≤
      8*B*E + (2*B*K*A + 2*D*A^2)*r^2 := by
  let u := fun y => r*mode κ a b (x.1,y)
  let v := fun y => Z (x.1,y)
  have hu : ∀ y, p y ≠ 0 → |u y| ≤ r*A := by
    intro y hy
    unfold u
    rw [abs_mul,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left ((mode_size _ _ _ _ _).trans (hm y hy)) hr
  have hd : ∀ y z, p y ≠ 0 → p z ≠ 0 → |u y-u z| ≤ r*K*|y-z| := by
    intro y z hy hz
    unfold u
    rw [← mul_sub,abs_mul,abs_of_nonneg hr,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mode_lip _ _ _ _ _ _).trans (hm' y z hy hz)) hr
  have hj : Integrable ({y | x.2 < y + u y}.indicator p) := by
    refine hp.indicator (measurableSet_lt measurable_const ?_)
    unfold u mode
    fun_prop
  have h₁ := column_compare (u := u) (v := v) hB hE hval (fun y z hy hz =>
    (hd y z hy hz).trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _))) (fun y hy =>
      (abs_sub_comm _ _).le.trans (he y hy)) hj hi
  have h₂ := column_taylor hp hB hD (mul_nonneg hr hK) (mul_nonneg hr hA) hval
    (fun y => hl y x.2) hu (fun y hy hz => hd y x.2 hy hz) hj
  rw [show displaced p Z x - profile p id x.2 - r*mode κ (p*a) (p*b) x =
    -(column p u x.2 - column p v x.2) +
    (column p u x.2 - profile p id x.2 - p x.2*u x.2) by
      rw [mode_weighted]
      change column p v x.2 - _ - r*(p x.2*mode κ a b (x.1,x.2)) = _
      unfold u
      ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end GsqgSingular.OldField
end
