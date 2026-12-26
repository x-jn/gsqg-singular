/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelEigen
public import Mathlib.Analysis.Asymptotics.Lemmas

@[expose] public section

/-!
# First harmonic approximation for the actual nonlinear graph

The inverse transform is taken against precisely two atoms. The
amplitude can have either sign. After horizontal differentiation the
linear term grows at rate κa, with a quadratic error uniform on both
closed components of the band.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ComplexConjugate ContDiff Topology
namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet Horizontal.StarProduct
open GraphLevel (signedDensity)

variable {α κ a ε r : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ} {m : ℕ}
  {v w : Jet (domain ε) m} {y : ℝ}

abbrev harmonics : Measure ℝ := Measure.dirac 1 + Measure.dirac (-1)

theorem harmonic_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : ℝ → E) : (∫ k, g k ∂harmonics) = g 1 + g (-1) := by
  rw [harmonics, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac,integral_dirac]

theorem harmonic_synthesis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (g : ℝ → E) (x : ℝ) :
    synth harmonics g x = phase x • g 1 + phase (-x) • g (-1) := by
  simp only [synth,harmonic_integral,one_mul,neg_one_mul,phase]

def pairData (v w : Jet (domain ε) m) (r k : ℝ) : Jet (domain ε) m :=
  if k = 1 then (-(r:ℂ)) • v else if k = -1 then (-(r:ℂ)) • w else 0

theorem pairData_spec (v w : Jet (domain ε) m) (κ r : ℝ) :
    Data harmonics κ (pairData v w r) ∧
      mass harmonics κ (pairData v w r) = |r| * (A κ 1 v + A κ (-1) w) := by
  constructor
  · refine ⟨StronglyMeasurable.ite (measurableSet_singleton 1)
      stronglyMeasurable_const (StronglyMeasurable.ite (measurableSet_singleton (-1))
        stronglyMeasurable_const stronglyMeasurable_const), ?_⟩
    exact (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))
  · rw [mass, harmonic_integral]
    simp only [pairData,ite_true,ite_eq_right (show (-1:ℝ) ≠ 1 by norm_num),A_smul,
      norm_neg,Complex.norm_real,Real.norm_eq_abs,mul_add]

theorem HarmonicPair.represents (hp : HarmonicPair α ε φ κ a f v w) (r : ℝ) :
    Represents harmonics (pairData v w r) (r • firstWave f) := by
  rintro ⟨x,y⟩ hy
  simp only [harmonic_synthesis, pairData, ite_true,
    ite_eq_right (show (-1:ℝ) ≠ 1 by norm_num), value_add, value_smul, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, hp.2.1, hp.1 hy, Complex.ofReal_mul, firstWave_eq]
  ring

theorem HarmonicPair.linear (hp : HarmonicPair α ε φ κ a f v w)
    (hy : y ∈ domain ε) (r x : ℝ) :
    synth harmonics (generatorSymbol α φ κ (pairData v w r) y) x =
      ((κ*a*r*firstWave f (x,y):ℝ):ℂ) := by
  obtain ⟨hp₁,hp₂⟩ := hp.2.2 y hy
  simp only [harmonic_synthesis,generatorSymbol,mul_one,mul_neg,pairData,ite_true,
    ite_eq_right (show (-1:ℝ) ≠ 1 by norm_num), value_smul,generator_smul,hp₁,hp₂,
    smul_eq_mul, Complex.ofReal_mul,firstWave_eq]
  simp only [hp.2.1,hp.1 hy]
  ring

/-- The first-order equation, with a bound on the nonlinear derivative
for an input made of the two leading modes only. -/
theorem HarmonicPair.error (hp : HarmonicPair α ε φ κ a f v w)
    (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ) (hε : ε ≤ 1/10)
    (hκ : 0 ≤ κ) (hm : 0 < m) (hf : Measurable f)
    {Q : ℝ} (hQ : ∀ y, |signedDensity φ y| ≤ Q)
    (hs : |r| * (A κ 1 v + A κ (-1) w) ≤ 1/32) (hy : y ∈ domain ε) (X : ℝ) :
    let K := potential α (greenConstant α)
    let D := fun s => GraphLevel.graphPotential K κ (signedDensity φ) (r • firstWave f) (κ*s,y)
    let C := greenConstant α * Q * ∫ z, majorant α z ∂strip
    DifferentiableAt ℝ D X ∧
      |deriv D X - κ*a*r*firstWave f (κ*X,y)| ≤
        512 * C * (A κ 1 v + A κ (-1) w)^2 * r^2 := by
  intro K D C
  obtain ⟨hu,he⟩ := pairData_spec v w κ r
  have hz : Measurable (r • firstWave f) := measurable_const.smul (firstWave_measurable hf)
  have hs' := he.trans_le hs
  have hc := (greenConstant_pos ha hb).le
  have hk := agrees_full α (greenConstant α)
  have hp' := (GraphLevel.signedDensity_smooth h).continuous
  have h₀ := fun t ht => signed_support h (show t ∉ domain ε from ht)
  have hI := horizontal ha hb hc hk measurable_const (by simp) hp' hQ h₀
    hu hκ hm hε hy hz (hp.represents r) hs' X
  have hE := horizontal_error ha hb hc hk measurable_const (by simp) hp' hQ h₀
    hu hκ hm hε hy hz (hp.represents r) hs' X
  refine ⟨hI.2.1.differentiableAt,?_⟩
  dsimp only at hE
  rw [generator_synthesis ha hb h hε hy, hp.linear hy, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, he] at hE
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hc ((abs_nonneg _).trans (hQ 0)))
    (integral_nonneg (majorant_nonneg _))
  have hsmall : (1 - 16*(|r| * (A κ 1 v + A κ (-1) w)))⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  refine hE.trans ((mul_le_mul_of_nonneg_left hsmall (mul_nonneg hC (sq_nonneg _))).trans_eq ?_)
  rw [mul_pow, mul_pow, sq_abs]
  ring

/-- For a C¹ representative of the two-sided spectral mode, the
physical graph potential has the correct linear term at the specified
sign. Both constants are independent of X, y and the amplitude r. -/
theorem firstWave_approximation (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hκ : 0 ≤ κ)
    (he : Band.GraphMode (Band.density φ) (α-1) κ 0 a f) (hf : ContDiff ℝ 1 f) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ r : ℝ, |r| ≤ R → ∀ y ∈ domain ε, ∀ X : ℝ,
      let K := potential α (greenConstant α)
      let D := fun s => GraphLevel.graphPotential K κ (signedDensity φ) (r • firstWave f) (κ*s,y)
      DifferentiableAt ℝ D X ∧ |deriv D X - κ*a*r*firstWave f (κ*X,y)| ≤ C*r^2 := by
  obtain ⟨v,w,_,hp⟩ := harmonic_pair ha hb h h₀ hε hκ Nat.zero_lt_one he hf.contDiffOn
  obtain ⟨Q,hq⟩ := signed_profile h
  have hQ : ∀ y, |signedDensity φ y| ≤ Q := by simpa using hq.bound
  let N := A κ 1 v + A κ (-1) w
  have hN : 0 ≤ N := add_nonneg (A_nonneg hκ _ _) (A_nonneg hκ _ _)
  have hC : 0 ≤ greenConstant α * Q * ∫ z, majorant α z ∂strip :=
    mul_nonneg (mul_nonneg (greenConstant_pos ha hb).le hq.nonneg)
      (integral_nonneg (majorant_nonneg α))
  refine ⟨1/32/(1+N), 512*(greenConstant α * Q * ∫ z, majorant α z ∂strip)*N^2,
    by positivity, by positivity, ?_⟩
  intro r hr y hy X
  have hh := (le_div_iff₀ (by positivity : 0 < 1+N)).mp hr
  exact hp.error ha hb h hε hκ Nat.zero_lt_one hf.continuous.measurable hQ
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (abs_nonneg r)).trans hh) hy X

/-- The positive spectral growth rate is the actual directional derivative
of the nonlinear graph velocity in the signed, real wave direction. -/
theorem firstWave_tangent (ha : 1 < α) (hb : α < 2) (h : Band.Bump ε φ)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hκ : 0 ≤ κ)
    (he : Band.GraphMode (Band.density φ) (α-1) κ 0 a f) (hf : ContDiff ℝ 1 f)
    (hy : y ∈ domain ε) (X : ℝ) :
    let K := potential α (greenConstant α)
    let D := fun r s : ℝ => GraphLevel.graphPotential K κ (signedDensity φ) (r • firstWave f) (κ*s,y)
    HasDerivAt (fun r => deriv (D r) X) (κ*a*firstWave f (κ*X,y)) 0 := by
  intro K D
  obtain ⟨R,C,hR,_,hE⟩ := firstWave_approximation ha hb h h₀ hε hκ he hf
  have hz : deriv (D 0) X = 0 := by
    have h' : |deriv (D 0) X - κ*a*0*firstWave f (κ*X,y)| ≤ C*0^2 :=
      (hE 0 (by simpa using hR.le) y hy X).2
    simpa using h'
  apply hasDerivAt_iff_isLittleO_nhds_zero.mpr
  refine (Asymptotics.IsBigO.of_bound C ?_).trans_isLittleO
    (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (by decide : 1 < 2))
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hR] with r hr
  have hr' : |r| ≤ R := by simpa [Metric.mem_ball,Real.dist_eq] using
    (Metric.mem_ball.mp hr).le
  rw [zero_add,hz,sub_zero,smul_eq_mul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg r),show r*(κ*a*firstWave f (κ*X,y)) =
      κ*a*r*firstWave f (κ*X,y) by ring]
  exact (hE r hr' y hy X).2

end GsqgSingular.GraphKernel
