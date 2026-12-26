/- Adapted from Jianuo Xu, https://github.com/x-jn/gsqg-blowup, Gsqg/ComplexStar.lean,
   commit 5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0.
   https://creativecommons.org/licenses/by/4.0/
   Imports and namespace changed for the present strip construction. -/
module

public import GsqgSingular.Horizontal.Star
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section

/-!
# Complex mixed convolution (Section 3.1, nl:star)

Split the product measure into four pieces before changing variables.
This matters since a noninteger shift does not preserve the atomic measure.
-/

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace GsqgSingular.Horizontal.ComplexStar
open Mixed

/-! ## Complex-valued coefficients -/

/-- Translating the first measure by minus a typical second frequency
preserves it. This holds for the pairs (dk,dk), (dk,atoms), (atoms,atoms),
but fails in the reverse order (atoms,dk). -/
def ShiftInvariant (μ ν : Measure ℝ) : Prop :=
  ∀ᵐ y ∂ν, ∀ h : ℝ → ℝ≥0∞, (∫⁻ x, h (x - y) ∂μ) = ∫⁻ x, h x ∂μ

theorem volume_shift (ν : Measure ℝ) : ShiftInvariant volume ν :=
  ae_of_all _ fun y h => by
    simp_rw [sub_eq_add_neg]
    exact lintegral_add_right_eq_self _ _

theorem atomic_shift (a : ℤ ↪ ℝ) (ha : ∀ i j, a (i + j) = a i + a j) :
    ShiftInvariant (atoms a) (atoms a) := by
  apply ae_atoms_iff.mpr
  intro j h
  simp only [atoms, lintegral_sum_measure, lintegral_dirac]
  rw [← (Equiv.addRight j).tsum_eq (fun i => h (a i - a j))]
  apply tsum_congr
  intro i
  rw [show Equiv.addRight j i = i + j from rfl, ha, add_sub_cancel_right]

/-- Shear taking an output/second-input pair to the two inputs. -/
def unsum : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun z := (z.1 - z.2, z.2)
  invFun z := (z.1 + z.2, z.2)
  left_inv := by intro z; simp
  right_inv := by intro z; simp
  measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd

variable {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {f g φ : ℝ → ℂ}

theorem ShiftInvariant.preserve (hs : ShiftInvariant μ ν) :
    MeasurePreserving unsum (μ.prod ν) (μ.prod ν) := by
  refine ⟨unsum.measurable, Measure.ext_of_lintegral _ fun H hH => ?_⟩
  rw [lintegral_map hH unsum.measurable, lintegral_prod_symm (fun z => H (unsum z))
    (hH.comp unsum.measurable).aemeasurable, lintegral_prod_symm _ hH.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hs] with y hy
  exact hy (fun x => H (x, y))

/-- One pairing of continuous or discrete inputs. -/
def pairing (ν : Measure ℝ) (f g : ℝ → ℂ) (k : ℝ) : ℂ :=
  ∫ y, f (k-y) * g y ∂ν

theorem ShiftInvariant.integrable_shifted (hs : ShiftInvariant μ ν)
    (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (fun z : ℝ × ℝ => f (z.1-z.2) * g z.2) (μ.prod ν) :=
  hs.preserve.integrable_comp_of_integrable (hf.mul_prod hg)

theorem ShiftInvariant.integrable_pairing (hs : ShiftInvariant μ ν)
    (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (pairing ν f g) μ :=
  (hs.integrable_shifted hf hg).integral_prod_left

/-- Every pairing gives the convolution against arbitrary bounded
measurable test functions. Tests of norm at most one suffice. -/
theorem ShiftInvariant.pairing_test (hs : ShiftInvariant μ ν)
    (hf : Integrable f μ) (hg : Integrable g ν)
    (hφ : Measurable φ) (hb : ∀ k, ‖φ k‖ ≤ 1) :
    (∫ k, φ k * pairing ν f g k ∂μ) =
      ∫ z, φ (z.1+z.2) * (f z.1 * g z.2) ∂μ.prod ν := by
  have hi : Integrable (fun z : ℝ × ℝ => φ z.1 * (f (z.1-z.2) * g z.2)) (μ.prod ν) :=
    (hs.integrable_shifted hf hg).bdd_mul
      (hφ.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun z => hb z.1)
  rw [← hs.preserve.integral_comp']
  have he : (fun z : ℝ × ℝ => φ ((unsum z).1+(unsum z).2) * (f (unsum z).1 * g (unsum z).2)) =
      (fun z => φ z.1 * (f (z.1-z.2) * g z.2)) := by
    ext z
    simp [unsum]
  rw [he, integral_prod _ hi]
  simp_rw [integral_const_mul]
  rfl

omit [SFinite μ] [SFinite ν] in
/-- Integrability of the product tested after frequency addition. -/
theorem integrable_test (hf : Integrable f μ) (hg : Integrable g ν)
    (hφ : Measurable φ) (hb : ∀ k, ‖φ k‖ ≤ 1) :
    Integrable (fun z : ℝ × ℝ => φ (z.1+z.2) * (f z.1 * g z.2)) (μ.prod ν) :=
  (hf.mul_prod hg).bdd_mul (hφ.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
    (ae_of_all _ fun z => hb (z.1 + z.2))


theorem ShiftInvariant.pairing_test_swap (hs : ShiftInvariant μ ν)
    (hf : Integrable f μ) (hg : Integrable g ν)
    (hφ : Measurable φ) (hb : ∀ k, ‖φ k‖ ≤ 1) :
    (∫ k, φ k * pairing ν f g k ∂μ) =
      ∫ z, φ (z.1+z.2) * (g z.1 * f z.2) ∂ν.prod μ := by
  have hs' : MeasurePreserving MeasurableEquiv.prodComm (μ.prod ν) (ν.prod μ) :=
    Measure.measurePreserving_swap
  rw [hs.pairing_test hf hg hφ hb, ← hs'.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change φ (z.1+z.2) * (f z.1 * g z.2) = φ (z.2+z.1) * (g z.2 * f z.1)
  rw [add_comm, mul_comm (f z.1)]

theorem integer_shift : ShiftInvariant (atoms integers) (atoms integers) :=
  atomic_shift _ (by simp)

/-- The Lebesgue coefficient receives three contributions. -/
def complexDiffuse (f g : ℝ → ℂ) : ℝ → ℂ :=
  pairing volume f g + pairing (atoms integers) f g + pairing (atoms integers) g f

/-- The complex mixed convolution, using the atomic–atomic pairing
only at integer output frequencies. -/
def complexStar (f g : ℝ → ℂ) : ℝ → ℂ :=
  assemble (complexDiffuse f g) (fun n => pairing (atoms integers) f g n)

theorem integrable_complexStar (hf : Integrable f mixed) (hg : Integrable g mixed) :
    Integrable (complexStar f g) mixed := by
  obtain ⟨hf', ha⟩ := integrable_add_measure.mp hf
  obtain ⟨hg', hb⟩ := integrable_add_measure.mp hg
  apply integrable_assemble_iff.mpr
  refine ⟨?_, (integrable_atoms_iff integers).mp (integer_shift.integrable_pairing ha hb)⟩
  exact (((volume_shift _).integrable_pairing hf' hg').add
    ((volume_shift _).integrable_pairing hf' hb)).add
    ((volume_shift _).integrable_pairing hg' ha)

/-- The second branch of (nl:star), with absolute convergence at
each individual integer. -/
theorem complexStar_int (hf : Integrable f mixed) (hg : Integrable g mixed) (n : ℤ) :
    Summable (fun i : ℤ => ‖f ((n : ℝ) - i) * g i‖) ∧
    complexStar f g n = ∑' i : ℤ, f ((n : ℝ) - i) * g i := by
  have hi := ae_atoms_iff.mp (integer_shift.integrable_shifted
    (integrable_add_measure.mp hf).2 (integrable_add_measure.mp hg).2).prod_right_ae n
  rw [complexStar, assemble_int]
  exact ⟨(integrable_atoms_iff integers).mp hi, integral_atoms hi⟩

/-- The first branch of (nl:star), with absolute convergence
of the integral and both series for almost every k off the grid. -/
theorem complexStar_off_grid (hf : Integrable f mixed) (hg : Integrable g mixed) :
    ∀ᵐ k ∂(volume : Measure ℝ), k ∉ range integers ∧
      Integrable (fun y => f (k-y) * g y) volume ∧
      Summable (fun i : ℤ => ‖f (k-i) * g i‖) ∧
      Summable (fun i : ℤ => ‖f i * g (k-i)‖) ∧
      complexStar f g k = (∫ y, f (k-y) * g y) +
        ∑' i : ℤ, (f (k-i) * g i + f i * g (k-i)) := by
  obtain ⟨hf', ha⟩ := integrable_add_measure.mp hf
  obtain ⟨hg', hb⟩ := integrable_add_measure.mp hg
  filter_upwards [(countable_range integers).ae_notMem volume,
    ((volume_shift _).integrable_shifted hf' hg').prod_right_ae,
    ((volume_shift _).integrable_shifted hf' hb).prod_right_ae,
    ((volume_shift _).integrable_shifted hg' ha).prod_right_ae] with k hk hii hij hji
  have h₁ : Summable (fun i : ℤ => ‖f (k-i) * g i‖) := (integrable_atoms_iff integers).mp hij
  have h₂ : Summable (fun i : ℤ => ‖f i * g (k-i)‖) := by
    simp_rw [mul_comm (f _)]
    exact (integrable_atoms_iff integers).mp hji
  refine ⟨hk, hii, h₁, h₂, ?_⟩
  rw [complexStar, assemble, dite_eq_right hk, complexDiffuse,
    h₁.of_norm.tsum_add h₂.of_norm]
  simp only [Pi.add_apply, pairing, add_assoc]
  congr 2
  · exact integral_atoms hij
  · simp_rw [mul_comm (f _)]
    exact integral_atoms hji


/-- Test against a bounded measurable function. This identifies the
density of the pushforward of f(k)g(k') d𝔪(k)d𝔪(k') under addition. -/
theorem complexStar_test (hf : Integrable f mixed) (hg : Integrable g mixed)
    (hφ : Measurable φ) (hb : ∀ k, ‖φ k‖ ≤ 1) :
    (∫ k, φ k * complexStar f g k ∂mixed) =
      ∫ z, φ (z.1+z.2) * (f z.1 * g z.2) ∂mixed.prod mixed := by
  obtain ⟨hf', hfa⟩ := integrable_add_measure.mp hf
  obtain ⟨hg', hga⟩ := integrable_add_measure.mp hg
  have ha := ((volume_shift _).integrable_pairing hf' hg').bdd_mul
    hφ.aestronglyMeasurable (ae_of_all _ hb)
  have hc := ((volume_shift _).integrable_pairing hf' hga).bdd_mul
    hφ.aestronglyMeasurable (ae_of_all _ hb)
  have hahc : Integrable (fun k => φ k * pairing volume f g k +
      φ k * pairing (atoms integers) f g k) volume := ha.add hc
  have hd := ((volume_shift _).integrable_pairing hg' hfa).bdd_mul
    hφ.aestronglyMeasurable (ae_of_all _ hb)
  have h₁ : (fun k => φ k * complexStar f g k) =ᵐ[volume]
      (fun k => φ k * pairing volume f g k + φ k * pairing (atoms integers) f g k +
        φ k * pairing (atoms integers) g f k) := by
    filter_upwards [show complexStar f g =ᵐ[volume] complexDiffuse f g from assemble_ae _ _]
      with k hk
    simp [hk, complexDiffuse, mul_add]
  have h₂ : (fun k => φ k * complexStar f g k) =ᵐ[atoms integers]
      (fun k => φ k * pairing (atoms integers) f g k) := by
    apply ae_atoms_iff.mpr
    simp [complexStar]
  have hi := (integrable_complexStar hf hg).bdd_mul hφ.aestronglyMeasurable (ae_of_all _ hb)
  have hcc := integrable_test hf' hg' hφ hb
  have hca := integrable_test hf' hga hφ hb
  have hac := integrable_test hfa hg' hφ hb
  have haa := integrable_test hfa hga hφ hb
  rw [mixed, integral_add_measure (integrable_add_measure.mp hi).1
    (integrable_add_measure.mp hi).2, integral_congr_ae h₁, integral_congr_ae h₂,
    integral_add hahc hd, integral_add ha hc, Measure.add_prod, Measure.prod_add,
    Measure.prod_add, integral_add_measure (hcc.add_measure hca) (hac.add_measure haa),
    integral_add_measure hcc hca, integral_add_measure hac haa, add_assoc,
    (volume_shift _).pairing_test hf' hg' hφ hb, (volume_shift _).pairing_test hf' hga hφ hb,
    (volume_shift _).pairing_test_swap hg' hfa hφ hb, integer_shift.pairing_test hfa hga hφ hb]


/-- The convolution identity on all measurable subsets of the output
frequency line, including singletons. -/
theorem complexStar_setIntegral (hf : Integrable f mixed) (hg : Integrable g mixed)
    (s : Set ℝ) (hs : MeasurableSet s) :
    (∫ k in s, complexStar f g k ∂mixed) =
      ∫ z in {z : ℝ × ℝ | z.1 + z.2 ∈ s}, f z.1 * g z.2 ∂mixed.prod mixed := by
  let χ := s.indicator (1 : ℝ → ℂ)
  have hχ : Measurable χ := measurable_const.indicator hs
  have hb : ∀ k, ‖χ k‖ ≤ 1 := by
    intro k
    by_cases hk : k ∈ s <;> simp [χ, hk]
  have h₁ : (fun k => χ k * complexStar f g k) = s.indicator (complexStar f g) := by
    ext k
    by_cases hk : k ∈ s <;> simp [χ, hk]
  have h₂ : (fun z : ℝ × ℝ => χ (z.1 + z.2) * (f z.1 * g z.2)) =
      {z : ℝ × ℝ | z.1 + z.2 ∈ s}.indicator (fun z => f z.1 * g z.2) := by
    ext z
    by_cases hz : z.1 + z.2 ∈ s <;> simp [χ, hz]
  have ht := complexStar_test hf hg hχ hb
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 + z.2 ∈ s} := (measurable_fst.add measurable_snd) hs
  rw [h₁, h₂, integral_indicator hs] at ht
  refine ht.trans ?_
  exact integral_indicator hm

/-- Uniqueness among integrable densities, up to 𝔪-null sets. -/
theorem complexStar_unique (hf : Integrable f mixed) (hg : Integrable g mixed)
    {u : ℝ → ℂ} (hu : Integrable u mixed)
    (h : ∀ s : Set ℝ, MeasurableSet s → (∫ k in s, u k ∂mixed) =
      ∫ z in {z : ℝ × ℝ | z.1 + z.2 ∈ s}, f z.1 * g z.2 ∂mixed.prod mixed) :
    u =ᵐ[mixed] complexStar f g :=
  Integrable.ae_eq_of_forall_setIntegral_eq _ _ hu (integrable_complexStar hf hg)
    fun s hs _ => (h s hs).trans (complexStar_setIntegral hf hg s hs).symm

/-- Inverse Fourier synthesis at a fixed vertical position. -/
def inverse (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ k, Complex.exp (↑(k*x) * Complex.I) * f k ∂mixed

/-- The product rule for the horizontal Fourier convention of §3.1. -/
theorem inverse_complexStar (hf : Integrable f mixed) (hg : Integrable g mixed) (x : ℝ) :
    inverse (complexStar f g) x = inverse f x * inverse g x := by
  unfold inverse
  rw [complexStar_test hf hg (φ := fun k => Complex.exp (↑(k*x) * Complex.I))
    (by fun_prop) (fun k => (Complex.norm_exp_ofReal_mul_I (k*x)).le), ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [add_mul, Complex.ofReal_add, Complex.exp_add]
  ac_rfl

end GsqgSingular.Horizontal.ComplexStar
