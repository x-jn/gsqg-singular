/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldHarmonic
public import GsqgSingular.FirstProfileModulus
public import GsqgSingular.FirstProfileScales
public import GsqgSingular.GraphLevelIdentity

@[expose] public section

/-!
# Local scalar Taylor estimates in physical coordinates

We use the vertical C¹ bound of the actual graph. Alternatively, the
second estimate only requires Lipschitz control on the fixed eigenmode.
The graph error is measured solely at the indicated horizontal point.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open OldField GraphLevel
open FirstProfile (harmonic supported column_small column_taylor vertical_lip)
open GraphKernel (firstWave)

variable {e B F η E r t f α μ L : ℝ} {x : Point} {lam φ p : ℝ → ℝ}
  {I : Set ℝ} {Z : Event → ℝ} {u : ℝ → ℂ}

def size (e : ℝ) (lam : ℝ → ℝ) (Z : Event → ℝ) (t X η : ℝ) : Prop :=
  ∀ y ∈ bands e, |Z ((t,lam t*X),y)| ≤ η

def slope (e : ℝ) (I : Set ℝ) (lam : ℝ → ℝ) (Z : Event → ℝ) (t X η : ℝ) : Prop :=
  ∀ y ∈ bands e, ‖fderivWithin ℝ Z (shape I (bands e))
    ((t,lam t*X),y) ((0,0),1)‖ ≤ η

def firstError (e : ℝ) (lam : ℝ → ℝ) (Z : Event → ℝ) (u : ℝ → ℂ)
    (t X r E : ℝ) : Prop :=
  ∀ y ∈ bands e, |Z ((t,lam t*X),y) - r * firstWave u (lam t*X,y)| ≤ E

theorem scalar_small (hp : Band.Bump e φ) (A : Admissible e I (signedDensity φ) Z)
    (ht : t ∈ I) (hb : ∀ y, |signedDensity φ y| ≤ B) (hη : 0 ≤ η)
    (h : size e lam Z t x.1 η) :
    |scalarPath (signedDensity φ) lam Z t x - strip φ x| ≤ 2*B*η := by
  rw [scalarPath,graph_eq,strip,← zero_column hp A.narrow]
  exact column_small A.integrable ((abs_nonneg _).trans (hb 0)) hη hb
    (fun y hy => h y (supported A hy)) (A.integrable_levels ht (lam t*x.1) x.2)

theorem scalar_linear (hp : Band.Bump e φ) (A : Admissible e I (signedDensity φ) Z)
    (ht : t ∈ I) (hb : ∀ y, |signedDensity φ y| ≤ B)
    (hl : ∀ y z, |signedDensity φ y-signedDensity φ z| ≤ B*|y-z|)
    (hη : 0 ≤ η) (h : size e lam Z t x.1 η) (hs : slope e I lam Z t x.1 η) :
    |scalarPath (signedDensity φ) lam Z t x - strip φ x -
      signedDensity φ x.2 * Z ((t,lam t*x.1),x.2)| ≤ 6*B*η^2 := by
  have hB := (abs_nonneg _).trans (hb 0)
  rw [scalarPath,graph_eq,strip,← zero_column hp A.narrow]
  refine (column_taylor (u := fun y => Z ((t,lam t*x.1),y)) A.integrable hB hB
    (mul_nonneg zero_le_two hη) hη hb (fun y => hl y x.2)
    (fun y hy => h y (supported A hy))
    (fun y hy hy' => vertical_lip A ht hη h hs (supported A hy) (supported A hy'))
    (A.integrable_levels ht (lam t*x.1) x.2)).trans_eq ?_
  ring

theorem scalar_mode (hp : Band.Bump e φ) (A : Admissible e I (signedDensity φ) Z)
    (ht : t ∈ I) (hb : ∀ y, |signedDensity φ y| ≤ B)
    (hl : ∀ y z, |signedDensity φ y-signedDensity φ z| ≤ B*|y-z|)
    (hη : 0 ≤ η) (hE : 0 ≤ E) (h : size e lam Z t x.1 η)
    (hs : slope e I lam Z t x.1 η) (he : firstError e lam Z u t x.1 r E) :
    |scalarPath (signedDensity φ) lam Z t x -
      (strip φ + r • harmonic (lam t) (signedDensity φ) u) x| ≤
      6*B*η^2 + B*E := by
  have hB := (abs_nonneg _).trans (hb 0)
  have h₁ := scalar_linear (x := x) hp A ht hb hl hη h hs
  let Y := x.2
  let a := Z ((t,lam t*x.1),Y)
  let b := firstWave u (lam t*x.1,Y)
  have h₂ : |signedDensity φ Y * (a-r*b)| ≤ B*E := by
    by_cases hy : signedDensity φ Y = 0
    · rw [hy,zero_mul,abs_zero]
      exact mul_nonneg hB hE
    rw [abs_mul]
    exact mul_le_mul (hb Y) (he Y (supported A hy)) (abs_nonneg _) hB
  have hh : ∀ v w : ℝ, v - (w + r * harmonic (lam t) (signedDensity φ) u x) =
      v-w-signedDensity φ x.2*Z ((t,lam t*x.1),x.2) + signedDensity φ Y*(a-r*b) := by
    intros
    unfold harmonic Y a b
    ring
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hh]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem scalar_mode_fixed (hp : Band.Bump e φ) (A : Admissible e I (signedDensity φ) Z)
    (ht : t ∈ I) (hb : ∀ y, |signedDensity φ y| ≤ B)
    (hl : ∀ y z, |signedDensity φ y-signedDensity φ z| ≤ B*|y-z|)
    (h : Band.SmoothWave e φ (α-1) f μ u) (hL : 0 ≤ L)
    (hw : ∀ y ∈ bands e, ∀ z ∈ bands e, ‖u y-u z‖ ≤ L*|y-z|)
    (hE : 0 ≤ E) (hr : 0 ≤ r) (hk : r*(4*L) ≤ 1/2)
    (he : firstError e lam Z u t x.1 r E) :
    |scalarPath (signedDensity φ) lam Z t x -
      (strip φ + r • harmonic (lam t) (signedDensity φ) u) x| ≤
      8*B*E + (32*B*L + 32*B)*r^2 := by
  have hB := (abs_nonneg _).trans (hb 0)
  have hu := h.smooth.continuous.measurable
  have h₁ : Measurable (waveCos u) :=
    measurable_const.mul (Complex.continuous_re.measurable.comp hu)
  have h₂ : Measurable (waveSin u) :=
    measurable_const.mul (Complex.continuous_im.measurable.comp hu)
  rw [scalarPath,graph_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← sub_sub,strip,
    ← zero_column hp A.narrow,harmonic_mode_eq]
  refine (graph_taylor (Z := fun z => Z ((t,lam t*z.1),z.2)) (κ := lam t) A.integrable h₁ h₂
    (by norm_num : (0:ℝ) ≤ 4) hB hB (by positivity : 0 ≤ 4*L) hE hr hk hb hl
    (fun y hy => eigen_amplitude A h hy) ?_ x (A.integrable_levels ht (lam t*x.1) x.2) ?_).trans_eq ?_
  · intro y z hy hz
    rw [mul_assoc]
    exact (wave_diff u y z).trans (mul_le_mul_of_nonneg_left
      (hw y (supported A hy) z (supported A hz)) (by norm_num))
  · intro y hy
    rw [← first_mode]
    exact he y (supported A hy)
  · ring

end GsqgSingular.MovingProfile
end
