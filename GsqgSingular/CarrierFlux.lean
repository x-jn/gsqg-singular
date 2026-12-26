/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierMean
public import GsqgSingular.CarrierCoefficient

@[expose] public section

/-!
# Intrinsic determination by the uncut graph potential

The primitive in the identification equation is computed directly from
derivatives of the uncut physical graph potential at zero amplitude.
The equation refers neither to the coefficient recursion nor to the
auxiliary Fourier forms. Even the mean of a comparison polynomial is
left free. For a classical solution of the equation we recover its
vanishing mean, prove analyticity, and identify the full Taylor series.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Finset GraphKernel Horizontal.VerticalJet
open scoped Topology Real

variable {α ε ω μ y r₀ : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    {p j : ℕ} {Z V : Coeff}

def taylorFlux (α ω : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff) (r y x : ℝ) : ℝ :=
  ∑ j ∈ Icc 1 p, r^j *
    (iteratedDeriv j (fun t => potentialChange α ω φ p Z t x y) 0 / (j.factorial:ℝ))

theorem potential_period (α ω : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff) (r y : ℝ) :
    Function.Periodic (fun x => potentialChange α ω φ p Z r x y) (2*π) := by
  intro x
  have hf (u v : ℝ) : displacement p Z r (u+2*π,v) = displacement p Z r (u,v) :=
    congrArg Complex.re (polynomial_periodic p Z r v u)
  have hs (t u : ℝ) : GraphLevel.separation ω (displacement p Z r) (x+2*π,y) (t,u) =
      GraphLevel.separation ω (displacement p Z r) (x,y) (t,u) := by
    simp only [GraphLevel.separation,hf,show x+2*π-ω*t = x-ω*t+2*π by ring]
  simp only [potentialChange,GraphLevel.graphPotential,hs,
    show ∀ x t u : ℝ, GraphLevel.separation ω 0 (x,y) (t,u) = y-u by
      intros; simp [GraphLevel.separation]]

theorem flux_period (α ω : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff) (r y : ℝ) :
    Function.Periodic (taylorFlux α ω φ p Z r y) (2*π) := by
  intro x
  have h : (fun t => potentialChange α ω φ p Z t (x+2*π) y) =
      fun t => potentialChange α ω φ p Z t x y :=
    funext fun t => potential_period α ω φ p Z t y x
  simp only [taylorFlux,h]

def radialData (α ε ω : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff)
    (x y : ℝ) (i : ℕ) :=
  (synth (form α ε ω φ p Z) i x y).re +
    if i ∈ Icc 1 p then (synth (line α ε ω φ Z) i x y).re else 0

theorem full_taylor (H : Region α ε ω φ) (hp : 1 ≤ p)
    (hZ : ∀ j k, Regular ε (Z j k)) (hz : ∀ j, Z j 0 = 0)
    (hre : ∀ r x y, (displacement p Z r (x,y) : ℂ) = polynomial p Z r x y)
    (x : ℝ) (hy : y ∈ domain ε) :
    HasFPowerSeriesAt (fun r => potentialChange α ω φ p Z r x y)
      (FormalMultilinearSeries.ofScalars ℝ (radialData α ε ω φ p Z x y)) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [hasFPowerSeriesAt_iff.mp (graph_taylor H hp hZ hz hre x hy)] with r hs
  let A := line α ε ω φ Z
  let a (i : ℕ) := if i ∈ Icc 1 p then (synth A i x y).re else 0
  have hL : HasSum (fun i => r^i * a i) (displacement p A r (x,y)) := by
    have e : displacement p A r (x,y) = ∑ i ∈ Icc 1 p, r^i * a i := by
      rw [displacement,polynomial,Complex.re_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [←Complex.ofReal_pow,Complex.re_ofReal_mul]
      simp only [a,hi,ite_true]
    rw [e]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by simp only [a,ite_eq_right hi,mul_zero]
  have hsum := hs.add hL
  simpa only [zero_add,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,radialData,
    mul_add,nonlinearChange,a,A,sub_add_cancel] using hsum

theorem flux_eq (H : Region α ε ω φ) (hp : 1 ≤ p)
    (hZ : ∀ j k, Regular ε (Z j k)) (hz : ∀ j, Z j 0 = 0)
    (hre : ∀ r x y, (displacement p Z r (x,y) : ℂ) = polynomial p Z r x y)
    (r x : ℝ) (hy : y ∈ domain ε) :
    taylorFlux α ω φ p Z r y x = displacement p (bundle α ε ω φ p Z) r (x,y) := by
  have ht := full_taylor H hp hZ hz hre x hy
  have ha : AnalyticAt ℝ (fun t => potentialChange α ω φ p Z t x y) 0 := ⟨_,ht⟩
  have he := ht.eq_formalMultilinearSeries (AnalyticAt.hasFPowerSeriesAt ha)
  rw [taylorFlux,displacement,polynomial,Complex.re_sum]
  refine sum_congr rfl fun i hi => ?_
  have hc := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ => q.coeff i) he
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hc
  rw [←hc,←Complex.ofReal_pow,Complex.re_ofReal_mul]
  simp only [radialData,hi,ite_true,bundle,synth_add,Complex.add_re,add_comm]

def ClassicalFlux (α ε ω μ : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff) (r₀ : ℝ) : Prop :=
  ∀ r ∈ Set.Ioo (0:ℝ) r₀, ∀ y ∈ domain ε, ∀ x,
    HasDerivAt (fun t => ω * taylorFlux α ω φ p Z r y t)
      (ω*μ*r * deriv (fun t => displacement p Z t (x,y)) r) x

theorem classicalFlux_iff (H : Region α ε ω φ) (hp : 1 ≤ p)
    (hZ : ∀ j k, Regular ε (Z j k)) (hz : ∀ j, Z j 0 = 0)
    (hre : ∀ r x y, (displacement p Z r (x,y) : ℂ) = polynomial p Z r x y) :
    ClassicalFlux α ε ω μ φ p Z r₀ ↔ Truncated α ε ω μ φ p Z r₀ := by
  let A := bundle α ε ω φ p Z
  have hd (r x : ℝ) {y} (hy : y ∈ domain ε) :
      HasDerivAt (fun t => ω * taylorFlux α ω φ p Z r y t)
        (ω * deriv (fun t => displacement p A r (t,y)) x) x := by
    have h : HasDerivAt (fun t => displacement p A r (t,y))
        (polynomial p (dx A) r x y).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (polynomial_hasDerivAt_x _ _ _ _ _)
    simp_rw [fun t => flux_eq H hp hZ hz hre r t hy]
    exact h.differentiableAt.hasDerivAt.const_mul _
  constructor
  · intro h r hr x y hy
    exact (h r hr y hy x).unique (hd r x hy)
  intro h r hr y hy x
  rw [h r hr x y hy]
  exact hd r x hy

theorem Solution.classical_flux (s : Solution α ε ω μ φ f p Z)
    (H : Region α ε ω φ) (R : Resolves α ε ω μ φ)
    (hf : Band.SmoothWave ε φ (α-1) ω μ f) (hp : 1 ≤ p) (r₀ : ℝ) :
    ClassicalFlux α ε ω μ φ p Z r₀ := by
  rw [classicalFlux_iff H hp s.regular (s.mean H R) (s.real H R hf)]
  exact fun r _ x _ hy => s.truncated H r x hy

/-- No mean constraint and no estimate are imposed on the competing array. -/
theorem Solution.unique_classical (s : Solution α ε ω μ φ f p Z)
    (H : Region α ε ω φ) (R : Resolves α ε ω μ φ)
    (hω : 0 < ω) (hμ : 0 < μ) (hp : 1 ≤ p) (hr : 0 < r₀)
    (h₁ : V 1 = seed ε f) (hV : ∀ j k, Regular ε (V j k))
    (hs : ∀ j k, V j k ≠ 0 → 1 ≤ j ∧ j ≤ p ∧ k ∈ shell j)
    (he : ∀ r ∈ Set.Ioo (0:ℝ) r₀, ∀ x, ∀ y ∈ domain ε,
      (displacement p V r (x,y):ℂ) = polynomial p V r x y)
    (h : ClassicalFlux α ε ω μ φ p V r₀) : V = Z := by
  have h₀ : V 0 = 0 := by
    funext k
    exact Classical.byContradiction fun hk => Nat.not_succ_le_zero _ (hs 0 k hk).1
  have hf (j) (hj : p < j) : V j = 0 := by
    funext k
    exact Classical.byContradiction fun hk => hj.not_ge (hs j k hk).2.1
  have hs' (j k) (hk : k ∉ shell j) : V j k = 0 :=
    Classical.byContradiction fun hv => hk (hs j k hv).2.2
  have hz := mean_zero_of_periodic
    (W := fun r y x => ω * taylorFlux α ω φ p V r y x)
    hω hμ hr hV hf h₀ hs' he
    (fun r _ y _ x => congrArg (ω * ·) (flux_period α ω φ p V r y x)) h
  have hre (r x y) : (displacement p V r (x,y) : ℂ) = polynomial p V r x y :=
    real_of_conj (polynomial_conj (conj_of_real hr hV hf h₀ hs' he) p r x y)
  exact s.unique_truncated H R hr h₀ h₁ hf hV hs' he
    ((classicalFlux_iff H hp hV hz hre).mp h)

end GsqgSingular.Carrier
