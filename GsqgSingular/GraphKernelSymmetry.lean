/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelMode
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# Reality and reflection of the graph coefficients

Vertical reflection changes the sign of the odd profile. The remaining
kernel has degree n - 1 in the derivative sign and each of the n
differences contributes one sign. Their product is even. Multiplication
by the horizontal frequency gives an odd velocity.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ComplexConjugate
namespace GsqgSingular.GraphKernel

theorem strip_neg : MeasurePreserving Neg.neg strip strip := by
  have hp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have h := hp.restrict_preimage (measurableSet_Icc (a := (-3:ℝ)) (b := 3))
  have he : Neg.neg ⁻¹' (Icc (-3:ℝ) 3) = Icc (-3:ℝ) 3 := by
    ext t
    change (-3 ≤ -t ∧ -t ≤ 3) ↔ _
    rw [mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [he] at h
  exact hp.prod h

theorem vertical_neg (n : ℕ) (α c r v : ℝ) :
    iteratedDeriv n (potential α c (-r)) (-v) =
      (-1:ℝ)^n * iteratedDeriv n (potential α c r) v := by
  have he : potential α c (-r) = fun t => potential α c r (-t) := by
    funext t
    simp only [potential, neg_sq]
  rw [he, iteratedDeriv_comp_neg, neg_neg, smul_eq_mul]

def oddInput (u : ℝ → ℂ) (t : ℝ) := -u (-t)

theorem delta_reflect (ω k y : ℝ) (u : ℝ → ℂ) (z : Point) :
    delta ω (-k) (-y) (oddInput u) (-z) = -delta ω k y u z := by
  simp only [delta, oddInput, Prod.fst_neg, Prod.snd_neg, neg_neg, mul_neg,
    neg_mul, neg_sub_neg, neg_sub]

theorem delta_conj (ω k y : ℝ) (u : ℝ → ℂ) (z : Point) :
    delta ω (-k) y (fun t => conj (u t)) z = conj (delta ω k y u z) := by
  simp only [delta, map_sub, map_mul, map_neg, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, neg_neg, mul_neg, neg_mul]

variable {ι : Type*} [Fintype ι] {α c ω y : ℝ} {χ p : ℝ → ℝ}
  {k : ι → ℝ} {u : ι → ℝ → ℂ}

theorem density_conj (α c : ℝ) (χ p : ℝ → ℝ) (ω : ℝ)
    (k : ι → ℝ) (u : ι → ℝ → ℂ) (y : ℝ) (z : Point) :
    modeDensity α c χ (fun t => (p t:ℂ)) ω (-k) (fun i t => conj (u i t)) y z =
      conj (modeDensity α c χ (fun t => (p t:ℂ)) ω k u y z) := by
  simp only [modeDensity, Pi.neg_apply, delta_conj, map_mul, map_prod]
  by_cases hz : z = 0 <;> simp [coefficient, hz]

theorem mode_conj
    (hi : Integrable (modeDensity α c χ (fun t => (p t:ℂ)) ω k u y) strip) :
    Integrable (modeDensity α c χ (fun t => (p t:ℂ)) ω (-k)
      (fun i t => conj (u i t)) y) strip ∧
    mode α c χ (fun t => (p t:ℂ)) ω (-k) (fun i t => conj (u i t)) y =
      conj (mode α c χ (fun t => (p t:ℂ)) ω k u y) := by
  constructor
  · rw [show modeDensity α c χ (fun t => (p t:ℂ)) ω (-k) (fun i t => conj (u i t)) y =
        _ from funext (density_conj α c χ p ω k u y)]
    exact hi.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hi.1)
      (Eventually.of_forall fun _ => (Complex.norm_conj _).le)
  · simp_rw [mode, density_conj, integral_conj]

theorem coefficient_reflect (hχ : Function.Even χ) (hp : Function.Odd p)
    (n : ℕ) (α c y : ℝ) (z : Point) :
    coefficient n α c χ (fun t => (p t:ℂ)) (-y) (-z) =
      (-1:ℂ)^(n+1) * coefficient n α c χ (fun t => (p t:ℂ)) y z := by
  by_cases hz : z = 0
  · simp [hz,coefficient]
  rw [coefficient, ite_eq_right (neg_ne_zero.mpr hz), coefficient, ite_eq_right hz,
    Prod.fst_neg, Prod.snd_neg, show -y - -z.2 = -(y-z.2) by ring,
    hp _, hχ _, vertical_neg]
  push_cast
  rw [pow_succ]
  ring

variable [Nonempty ι]

theorem density_reflect (hχ : Function.Even χ) (hp : Function.Odd p)
    (α c ω : ℝ) (k : ι → ℝ) (u : ι → ℝ → ℂ) (y : ℝ) (z : Point) :
    modeDensity α c χ (fun t => (p t:ℂ)) ω (-k) (fun i => oddInput (u i)) (-y) (-z) =
      modeDensity α c χ (fun t => (p t:ℂ)) ω k u y z := by
  simp only [modeDensity, Pi.neg_apply, delta_reflect, Finset.prod_neg, Finset.card_univ,
    coefficient_reflect hχ hp, Nat.sub_add_cancel Fintype.card_pos]
  rw [mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

theorem mode_reflect (hχ : Function.Even χ) (hp : Function.Odd p)
    (hi : Integrable (modeDensity α c χ (fun t => (p t:ℂ)) ω k u y) strip) :
    Integrable (modeDensity α c χ (fun t => (p t:ℂ)) ω (-k)
      (fun i => oddInput (u i)) (-y)) strip ∧
    mode α c χ (fun t => (p t:ℂ)) ω (-k) (fun i => oddInput (u i)) (-y) =
      mode α c χ (fun t => (p t:ℂ)) ω k u y := by
  let F := modeDensity α c χ (fun t => (p t:ℂ)) ω (-k) (fun i => oddInput (u i)) (-y)
  have he : F ∘ Neg.neg = modeDensity α c χ (fun t => (p t:ℂ)) ω k u y :=
    funext (density_reflect hχ hp α c ω k u y)
  have h : Integrable (F ∘ Neg.neg) strip := he.symm ▸ hi
  refine ⟨(strip_neg.integrable_comp_emb measurableEmbedding_neg).mp h, ?_⟩
  change (∫ z, F z ∂strip) = _
  rw [← strip_neg.integral_comp measurableEmbedding_neg F]
  exact integral_congr_ae (Eventually.of_forall (congrFun he))

/-- For odd real input modes the potential is even and its horizontal
derivative has the required conjugate-odd symmetry. -/
theorem velocity_odd (hχ : Function.Even χ) (hp : Function.Odd p)
    (hu : ∀ i t, u i (-t) = -conj (u i t))
    (hi : Integrable (modeDensity α c χ (fun t => (p t:ℂ)) ω k u y) strip) (κ : ℝ) :
    let M := mode α c χ (fun t => (p t:ℂ)) ω k u
    M (-y) = conj (M y) ∧
      Complex.I * κ * M (-y) = -conj (Complex.I * κ * M y) := by
  intro M
  obtain ⟨hI,hC⟩ := mode_conj hi
  have hR := (mode_reflect hχ hp hI).2
  have he : (fun i => oddInput (fun t => conj (u i t))) = u := by
    funext i t
    simp [oddInput,hu]
  rw [he, neg_neg, hC] at hR
  have hM : M (-y) = conj (M y) := hR
  refine ⟨hM, ?_⟩
  rw [hM]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]

end GsqgSingular.GraphKernel
