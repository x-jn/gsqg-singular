/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierTruncated
public import GsqgSingular.Horizontal.LatticeInverse
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

/-!
# Recovering the coefficient equations from the real identity

A real identity on any interval of positive length determines all the
amplitude coefficients. Integrating over one horizontal period then
gives the signed homological equations, including the mean.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Finset GraphKernel Horizontal Horizontal.VerticalJet MeasureTheory
open scoped ComplexConjugate

variable {α ε ω μ y r₀ : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ} {p j : ℕ}
    {k : ℤ} {Z V : Coeff}

open Polynomial in
theorem separate_amplitudes (S : Finset ℕ) (hr : 0 < r₀) (A B : ℕ → ℂ)
    (he : ∀ r ∈ Set.Ioo (0:ℝ) r₀,
      ∑ i ∈ S, (r:ℂ)^i * A i = ∑ i ∈ S, (r:ℂ)^i * B i)
    (hj : j ∈ S) : A j = B j := by
  let P (a : ℕ → ℂ) := ∑ i ∈ S, C (a i) * X^i
  have h (a : ℕ → ℂ) (r : ℝ) :
      (P a).eval (r:ℂ) = ∑ i ∈ S, (r:ℂ)^i * a i := by
    simp only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have ha : P A = P B := by
    apply eq_of_infinite_eval_eq
    refine ((Set.Ioo_infinite hr).image Complex.ofReal_injective.injOn).mono ?_
    rintro _ ⟨r,hr',rfl⟩
    exact (h A r).trans ((he r hr').trans (h B r).symm)
  have hc (a : ℕ → ℂ) : (P a).coeff j = a j := by
    unfold P
    rw [finsetSum_coeff,sum_eq_single_of_mem j hj]
    · simp only [coeff_C_mul_X_pow,ite_true]
    · intro i _ hi
      rw [coeff_C_mul_X_pow,ite_eq_right (Ne.symm hi)]
  exact (hc A).symm.trans ((congrArg (fun q : Polynomial ℂ => q.coeff j) ha).trans (hc B))

private def unitGrid : Capped.Grid := ⟨1,by decide⟩

theorem separate_frequencies (S : Finset ℤ) (A B : ℤ → ℂ)
    (he : ∀ x : ℝ, ∑ l ∈ S, phase (l*x) * A l = ∑ l ∈ S, phase (l*x) * B l)
    (hk : k ∈ S) : A k = B k := by
  have hp (l : ℤ) (x : ℝ) : phase (l*x) = Capped.phase unitGrid l x := by
    simp [Capped.phase,unitGrid,Capped.Grid.freq,phase]
  let w (x : ℝ) := Capped.phase unitGrid (-k) x
  have hi (a : ℤ → ℂ) :
      (∫ x in unitGrid.cell, w x * (∑ l ∈ S, phase (l*x) * a l)) =
        (unitGrid.period:ℂ) * a k := by
    simp_rw [Finset.mul_sum,hp,← mul_assoc,w,Capped.phase_product]
    rw [integral_finsetSum,sum_eq_single_of_mem k hk]
    · rw [sub_self,integral_mul_const,Capped.integral_phase_zero]
    · intro l _ hl
      rw [integral_mul_const,Capped.integral_phase_ne_zero _ (sub_ne_zero.mpr hl),zero_mul]
    · intro l _
      have hc : Continuous (fun x => Capped.phase unitGrid (l-k) x * a l) := by
        unfold Capped.phase
        fun_prop
      exact hc.continuousOn.integrableOn_compact isCompact_Icc
  have hn : (unitGrid.period:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr unitGrid.period_pos.ne'
  apply mul_left_cancel₀ hn
  rw [←hi A,←hi B]
  simp_rw [he]


theorem dr_conj (h : ∀ j k t, Z j (-k) t = conj (Z j k t)) (p : ℕ) (r x y : ℝ) :
    conj (dr p Z r x y) = dr p Z r x y := by
  rw [dr,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,map_mul,map_natCast,map_pow,Complex.conj_ofReal,synth_conj (h i)]

theorem Region.bundle_conj (H : Region α ε ω φ)
    (hZ : ∀ j k, Regular ε (Z j k)) (h : ∀ j k y, Z j (-k) y = conj (Z j k y))
    (p j : ℕ) (k : ℤ) (y : ℝ) :
    bundle α ε ω φ p Z j (-k) y = conj (bundle α ε ω φ p Z j k y) := by
  have h₁ : line α ε ω φ Z j (-k) y = conj (line α ε ω φ Z j k y) :=
    H.term_conj (v := singleton j k) (by decide) (fun _ => hZ j k) (fun _ => h j k) y
  simp only [bundle,Pi.add_apply,map_add,h₁,
    H.form_conj (fun i _ => hZ i) (fun i _ => h i) k y]

theorem dx_conj (h : ∀ j k t, Z j (-k) t = conj (Z j k t)) (j : ℕ) (k : ℤ) (y : ℝ) :
    dx Z j (-k) y = conj (dx Z j k y) := by
  simp only [dx,Int.cast_neg,map_mul,Complex.conj_I,map_intCast,h,neg_mul,mul_neg]

def Truncated (α ε ω μ : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff) (r₀ : ℝ) : Prop :=
  ∀ r ∈ Set.Ioo (0:ℝ) r₀, ∀ x, ∀ y ∈ domain ε,
    ω*μ*r * deriv (fun t => displacement p Z t (x,y)) r =
      ω * deriv (fun t => displacement p (bundle α ε ω φ p Z) r (t,y)) x


theorem Truncated.expanded (he : Truncated α ε ω μ φ p Z r₀)
    (H : Region α ε ω φ) (hZ : ∀ j k, Regular ε (Z j k))
    (h : ∀ j k y, Z j (-k) y = conj (Z j k y))
    {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) r₀) (x : ℝ) (hy : y ∈ domain ε) :
    ∑ i ∈ Icc 1 p, (r:ℂ)^i * (((i*(ω*μ):ℝ):ℂ) * synth Z i x y) =
    ∑ i ∈ Icc 1 p, (r:ℂ)^i * ((ω:ℂ) * synth (dx (bundle α ε ω φ p Z)) i x y) := by
  let F := bundle α ε ω φ p Z
  have h₁ : HasDerivAt (fun t => displacement p Z t (x,y)) (dr p Z r x y).re r :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (polynomial_hasDerivAt_r _ _ _ _ _)
  have h₂ : HasDerivAt (fun t => displacement p F r (t,y))
      (polynomial p (dx F) r x y).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (polynomial_hasDerivAt_x _ _ _ _ _)
  have hc := congrArg Complex.ofReal (he r hr x y hy)
  rw [h₁.deriv,h₂.deriv,Complex.ofReal_mul,Complex.ofReal_mul ω,
    real_of_conj (dr_conj h p r x y),
    real_of_conj (polynomial_conj (dx_conj (H.bundle_conj hZ h p)) p r x y)] at hc
  rw [← rate_dr,hc,polynomial,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _


theorem Truncated.equation (he : Truncated α ε ω μ φ p Z r₀)
    (H : Region α ε ω φ) (hr : 0 < r₀) (hZ : ∀ j k, Regular ε (Z j k))
    (h : ∀ j k y, Z j (-k) y = conj (Z j k y))
    (hj : j ∈ Icc 1 p) (hk : k ∈ shell j) :
    Equation α ε ω μ φ j k (form α ε ω φ p Z j k) (Z j k) := by
  intro y hy
  let F := bundle α ε ω φ p Z
  let a := ((j*(ω*μ):ℝ):ℂ)
  have hi (x : ℝ) : a * synth Z j x y = (ω:ℂ) * synth (dx F) j x y :=
    separate_amplitudes (Icc 1 p) hr
      (fun i => ((i*(ω*μ):ℝ):ℂ) * synth Z i x y)
      (fun i => (ω:ℂ) * synth (dx F) i x y)
      (fun _ hi => he.expanded H hZ h hi x hy) hj
  have hk' : a * Z j k y = (ω:ℂ) * dx F j k y := by
    refine separate_frequencies (shell j) (fun l => a * Z j l y)
      (fun l => (ω:ℂ) * dx F j l y) (fun x => ?_) hk
    have hx := hi x
    rw [synth,synth,mul_sum,mul_sum] at hx
    exact (sum_congr rfl (fun _ _ => mul_left_comm _ _ _)).trans
      (hx.trans (sum_congr rfl (fun _ _ => mul_left_comm _ _ _)))
  rw [hk',generator,dx]
  unfold F
  rw [bundle,Pi.add_apply,Pi.add_apply,Pi.add_apply,H.line_eq (hZ j k) hy]
  push_cast
  ring


/-- Reality on a positive amplitude interval suffices for reality of all
the signed Fourier coefficients. The zero extension outside E is part of
the definition of regularity. -/
theorem conj_of_real (hr : 0 < r₀)
    (hZ : ∀ j k, Regular ε (Z j k)) (hf : ∀ j, p < j → Z j = 0) (h₀ : Z 0 = 0)
    (hs : ∀ j k, k ∉ shell j → Z j k = 0)
    (he : ∀ r ∈ Set.Ioo (0:ℝ) r₀, ∀ x, ∀ y ∈ domain ε,
      (displacement p Z r (x,y):ℂ) = polynomial p Z r x y)
    (j : ℕ) (k : ℤ) (y : ℝ) :
    Z j (-k) y = conj (Z j k y) := by
  by_cases hy : y ∈ domain ε
  swap
  · simp [(hZ _ _).outside hy]
  by_cases hj : j ∈ Icc 1 p
  swap
  · have hj' : j = 0 ∨ p < j := by rw [mem_Icc] at hj; omega
    rcases hj' with rfl | hj'
    · simp [h₀]
    · simp [hf j hj']
  by_cases hk : k ∈ shell j
  swap
  · rw [hs _ _ (mt shell_neg.mp hk),hs _ _ hk]
    simp
  have hr' (x : ℝ) : conj (synth Z j x y) = synth Z j x y := by
    refine separate_amplitudes (Icc 1 p) hr
      (fun i => conj (synth Z i x y)) (fun i => synth Z i x y) (fun r h => ?_) hj
    have hc : conj (polynomial p Z r x y) = polynomial p Z r x y := by
      rw [← he r h x y hy,Complex.conj_ofReal]
    simpa only [polynomial,map_sum,map_mul,map_pow,Complex.conj_ofReal] using hc
  have hi (x : ℝ) := hr' (-x)
  refine (separate_frequencies (shell j) (fun l => conj (Z j l y)) (fun l => Z j (-l) y)
    (fun x => ?_) hk).symm
  have hx := hi x
  rw [synth,map_sum,←shell_neg_sum j (fun l => phase (l*(-x)) * Z j l y)] at hx
  simpa only [Int.cast_neg,neg_mul,mul_neg,neg_neg,phase_neg,map_mul,starRingEnd_self_apply]
    using hx


theorem solution_of_truncated (H : Region α ε ω φ) (hr : 0 < r₀)
    (h₀ : Z 0 = 0) (h₁ : Z 1 = seed ε f) (hf : ∀ j, p < j → Z j = 0)
    (hZ : ∀ j k, Regular ε (Z j k)) (hs : ∀ j k, k ∉ shell j → Z j k = 0)
    (he : ∀ r ∈ Set.Ioo (0:ℝ) r₀, ∀ x, ∀ y ∈ domain ε,
      (displacement p Z r (x,y):ℂ) = polynomial p Z r x y)
    (h : Truncated α ε ω μ φ p Z r₀) : Solution α ε ω μ φ f p Z := by
  refine ⟨h₀,h₁,hf,hZ,?_⟩
  intro j hj k
  by_cases hk : k ∈ shell j
  · exact h.equation H hr hZ (conj_of_real hr hZ hf h₀ hs he) hj hk
  rw [form_zero hk,hs j k hk]
  exact Equation.zero α ε ω μ φ j k

theorem Solution.unique_truncated (s : Solution α ε ω μ φ f p Z)
    (H : Region α ε ω φ) (R : Resolves α ε ω μ φ)
    (hr : 0 < r₀) (h₀ : V 0 = 0) (h₁ : V 1 = seed ε f)
    (hf : ∀ j, p < j → V j = 0) (hV : ∀ j k, Regular ε (V j k))
    (hs : ∀ j k, k ∉ shell j → V j k = 0)
    (he : ∀ r ∈ Set.Ioo (0:ℝ) r₀, ∀ x, ∀ y ∈ domain ε,
      (displacement p V r (x,y):ℂ) = polynomial p V r x y)
    (h : Truncated α ε ω μ φ p V r₀) : V = Z :=
  (solution_of_truncated H hr h₀ h₁ hf hV hs he h).unique H R s

end GsqgSingular.Carrier
