/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelJetSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

/-!
# Mixed derivatives of the physical graph potential

A vertical component of order r has m-r horizontal derivatives with
values in the sup norm on the two closed intervals. The same summable
majorant controls the full range of orders and all physical positions.
-/

noncomputable section
open MeasureTheory Filter Set
namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet

variable {m h : ℕ} {ε ω : ℝ} {μ : Measure ℝ} {u : ℝ → Jet (domain ε) m}
  {D : KernelData ε m} {hω : 0 ≤ ω} {r : Fin (m+1)}

def mixedMode (D : KernelData ε m) (hω : 0 ≤ ω) (u : ℝ → Jet (domain ε) m)
    (r : Fin (m+1)) (h n : ℕ) (X : ℝ) (k : Fin (n+1) → ℝ) : C(domain ε,ℂ) :=
  (↑((∑ i, k i)*ω) * Complex.I)^h •
    coord (domain ε) m r (jetFrequency D hω u (ω*X) n k)

def mixedTerm (μ : Measure ℝ) (D : KernelData ε m) (hω : 0 ≤ ω)
    (u : ℝ → Jet (domain ε) m) (r : Fin (m+1)) (h n : ℕ) (X : ℝ) :=
  ∫ k, mixedMode D hω u r h n X k ∂frequencies (Fin (n+1)) μ

def mixedSeries (μ : Measure ℝ) (D : KernelData ε m) (hω : 0 ≤ ω)
    (u : ℝ → Jet (domain ε) m) (r : Fin (m+1)) (h : ℕ) (X : ℝ) :=
  ∑' n, mixedTerm μ D hω u r h n X

theorem mixedMode_derivative (D : KernelData ε m) (hω : 0 ≤ ω)
    (u : ℝ → Jet (domain ε) m) (r : Fin (m+1)) (h n : ℕ) (X : ℝ) (k : Fin (n+1) → ℝ) :
    HasDerivAt (fun s => mixedMode D hω u r h n s k)
      (mixedMode D hω u r (h+1) n X k) X := by
  let K := ∑ i, k i
  let a := ↑(K*ω) * Complex.I
  let M := coord (domain ε) m r (D.result hω k (fun i => u (k i)))
  have hl : HasDerivAt (fun s => K * (ω*s)) (K*ω) X := by
    simpa using (((hasDerivAt_id' X).const_mul ω).const_mul K)
  have hd := ((hl.ofReal_comp.mul_const Complex.I).cexp.smul_const M).const_smul (a^h)
  simp only [mixedMode, jetFrequency, map_smul, phase]
  convert! hd using 1
  simp only [← mul_smul, pow_succ, a, K]
  congr 1
  ring

/-- The physical derivative weight costs one P factor per derivative. -/
theorem mixedMode_bound (D : KernelData ε m) (hω : 0 ≤ ω) (u : ℝ → Jet (domain ε) m)
    (hr : h ≤ m-r.val) (n : ℕ) (X : ℝ) (k : Fin (n+1) → ℝ) :
    ‖mixedMode D hω u r h n X k‖ ≤ outputCost D (fun _ => 1) hω u k := by
  simp only [mixedMode, jetFrequency, map_smul, norm_smul, norm_pow, norm_mul,
    Complex.norm_I, norm_phase, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hω, outputCost, Finset.prod_const_one]
  refine le_trans ?_ (coord_le_A hω _ _ r)
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hp : |∑ i, k i| * ω ≤ P ω (∑ i, k i) := by
    rw [mul_comm]
    exact le_add_of_nonneg_left zero_le_one
  exact (pow_le_pow_left₀ (by positivity) hp h).trans (pow_le_pow_right₀ (one_le_P hω _) hr)

variable [SigmaFinite μ]

theorem mixedMode_integrable (D : KernelData ε m) (hω : 0 ≤ ω) (hu : Data μ ω u)
    (hr : h ≤ m-r.val) (n : ℕ) (X : ℝ)
    (hi : Integrable (outputCost D (fun _ => 1) hω u) (frequencies (Fin (n+1)) μ)) :
    Integrable (mixedMode D hω u r h n X) (frequencies (Fin (n+1)) μ) := by
  have hh : Measurable (fun k : Fin (n+1) → ℝ => (↑((∑ i, k i)*ω) * Complex.I)^h) := by
    fun_prop
  exact hi.mono' (hh.aestronglyMeasurable.smul
    ((coord _ _ r).continuous.comp_aestronglyMeasurable (jetFrequency_measurable D hu hω _ _)))
    (Eventually.of_forall (mixedMode_bound D hω u hr n X))

def budgetIntegral (μ : Measure ℝ) (D : KernelData ε m)
    (hω : 0 ≤ ω) (u : ℝ → Jet (domain ε) m) (n : ℕ) :=
  ∫ k, outputCost D (fun _ => 1) hω u k ∂frequencies (Fin (n+1)) μ

omit [SigmaFinite μ] in
theorem mixedTerm_bound (D : KernelData ε m) (hω : 0 ≤ ω) (u : ℝ → Jet (domain ε) m)
    (hr : h ≤ m-r.val) (n : ℕ) (X : ℝ)
    (hi : Integrable (outputCost D (fun _ => 1) hω u) (frequencies (Fin (n+1)) μ)) :
    ‖mixedTerm μ D hω u r h n X‖ ≤ budgetIntegral μ D hω u n :=
  norm_integral_le_of_norm_le hi (Eventually.of_forall (mixedMode_bound D hω u hr n X))

theorem mixedTerm_continuous (D : KernelData ε m) (hω : 0 ≤ ω)
    (hu : Data μ ω u) (hr : h ≤ m-r.val) (n : ℕ)
    (hi : Integrable (outputCost D (fun _ => 1) hω u) (frequencies (Fin (n+1)) μ)) :
    Continuous (mixedTerm μ D hω u r h n) :=
  continuous_of_dominated (F := mixedMode D hω u r h n)
    (fun X => (mixedMode_integrable D hω hu hr n X hi).1)
    (fun X => Eventually.of_forall (mixedMode_bound D hω u hr n X)) hi
    (Eventually.of_forall fun k => continuous_iff_continuousAt.mpr
      fun X => (mixedMode_derivative D hω u r h n X k).continuousAt)

theorem mixedTerm_derivative (D : KernelData ε m) (hω : 0 ≤ ω)
    (hu : Data μ ω u) (hr : h < m-r.val) (n : ℕ) (X : ℝ)
    (hi : Integrable (outputCost D (fun _ => 1) hω u) (frequencies (Fin (n+1)) μ)) :
    HasDerivAt (mixedTerm μ D hω u r h n) (mixedTerm μ D hω u r (h+1) n X) X := by
  have hI (s : ℝ) := mixedMode_integrable D hω hu hr.le n s hi
  have hI' := mixedMode_integrable D hω hu (Nat.succ_le_of_lt hr) n X hi
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := mixedMode D hω u r h n) (F' := mixedMode D hω u r (h+1) n)
    (s := univ) (x₀ := X) univ_mem (Eventually.of_forall fun s => (hI s).1)
    (hI X) hI'.1 (Eventually.of_forall fun k s _ =>
      mixedMode_bound D hω u (Nat.succ_le_of_lt hr) n s k) hi
      (Eventually.of_forall fun k s _ => mixedMode_derivative D hω u r h n s k)).2

theorem mixed_regular (D : KernelData ε m) (hω : 0 ≤ ω)
    (hu : Data μ ω u) (hs : mass μ ω (fun k => firstJet D.order (u k)) < 1/8)
    (r : Fin (m+1)) :
    ContDiff ℝ (m-r.val : ℕ) (mixedSeries μ D hω u r 0) ∧
      ∀ h ≤ m-r.val, iteratedDeriv h (mixedSeries μ D hω u r 0) =
        mixedSeries μ D hω u r h := by
  obtain ⟨hi,hg⟩ := all_orders_summable D hω hu.unitWeight
    (by simpa only [weightedMass, mass, one_mul] using hs)
  let F := mixedSeries μ D hω u r
  have hc (h : ℕ) (hr : h ≤ m-r.val) : Continuous (F h) :=
    continuous_tsum (fun n => mixedTerm_continuous D hω hu hr n (hi n))
      hg (fun n X => mixedTerm_bound D hω u hr n X (hi n))
  have hd (h : ℕ) (hr : h < m-r.val) (X : ℝ) :
      HasDerivAt (F h) (F (h+1) X) X := by
    apply hasDerivAt_tsum_of_isPreconnected
      (g := mixedTerm μ D hω u r h) (g' := mixedTerm μ D hω u r (h+1)) (y₀ := 0)
      hg isOpen_univ isPreconnected_univ
    · exact fun n s _ => mixedTerm_derivative D hω hu hr n s (hi n)
    · exact fun n s _ => mixedTerm_bound D hω u (Nat.succ_le_of_lt hr) n s (hi n)
    · exact mem_univ _
    · exact Summable.of_norm_bounded hg (fun n => mixedTerm_bound D hω u hr.le n 0 (hi n))
    · exact mem_univ _
  have he (h : ℕ) (hr : h ≤ m-r.val) : iteratedDeriv h (F 0) = F h := by
    induction h with
    | zero => exact iteratedDeriv_zero
    | succ h ih =>
      rw [iteratedDeriv_succ, ih (Nat.le_of_succ_le hr)]
      exact funext fun X => (hd h hr X).deriv
  refine ⟨contDiff_nat_iff_iteratedDeriv.mpr ⟨?_,?_⟩,he⟩
  · intro h hr
    exact (he h hr).symm ▸ hc h hr
  · intro h hr
    change Differentiable ℝ (iteratedDeriv h (F 0))
    rw [he h hr.le]
    exact fun X => (hd h hr X).differentiableAt

theorem mixed_coordinate (D : KernelData ε m) (hω : 0 ≤ ω)
    (hu : Data μ ω u) (hs : mass μ ω (fun k => firstJet D.order (u k)) < 1/8)
    (r : Fin (m+1)) (X : ℝ) :
    mixedSeries μ D hω u r 0 X =
      coord (domain ε) m r (jetSeries μ D hω u (ω*X)) := by
  obtain ⟨hi,_,hg⟩ := jetSeries_bound D hu hω hs (ω*X)
  have he := (coord (domain ε) m r).hasSum hg
  have hh (n : ℕ) :
      coord (domain ε) m r
        (∫ k, jetFrequency D hω u (ω*X) n k ∂frequencies (Fin (n+1)) μ) =
      mixedTerm μ D hω u r 0 n X := by
    rw [← (coord (domain ε) m r).integral_comp_comm (hi n)]
    simp only [mixedTerm, mixedMode, pow_zero, one_smul]
  simp only [hh] at he
  exact he.tsum_eq

/-- The derivative in physical X of order h and the vertical one-sided
derivative of order r are both represented by the actual mode integrals,
as long as h+r ≤ m. The map in X is continuous in the sup norm in y. -/
theorem graph_mixed (D : KernelData ε m) {p : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {f : Field}
    (hq : D.q = fun t => (p t:ℂ)) (hK : Agrees K D.α D.c D.χ)
    (hu : Data μ ω u) (hω : 0 ≤ ω) (hs : mass μ ω (fun k => firstJet D.order (u k)) ≤ 1/32)
    (hf : Measurable f) (hrep : Represents μ u f) (r : Fin (m+1)) :
    let Y := fun X y => iteratedDerivWithin r.val
      (fun t => (graphDifference K ω p f (ω*X) t:ℂ)) (domain ε) y
    ContDiff ℝ (m-r.val : ℕ) (mixedSeries μ D hω u r 0) ∧
    (∀ X : ℝ, ∀ y : domain ε, mixedSeries μ D hω u r 0 X y = Y X y) ∧
    ∀ h ≤ m-r.val, ∀ X : ℝ, ∀ y : domain ε,
      iteratedDeriv h (fun s => Y s y) X = mixedSeries μ D hω u r h X y := by
  intro Y
  have hs' : mass μ ω (fun k => firstJet D.order (u k)) < 1/8 := by linarith
  obtain ⟨hc,hd⟩ := mixed_regular D hω hu hs' r
  have he (X : ℝ) (y : domain ε) : mixedSeries μ D hω u r 0 X y = Y X y := by
    rw [mixed_coordinate D hω hu hs' r X]
    exact (graph_vertical D hq hK hu hω hs hf hrep _).2 r y
  refine ⟨hc, he, ?_⟩
  intro j hj X y
  have hh (i : ℕ) (hi : i ≤ m-r.val) :
      iteratedDeriv i (fun s => Y s y) = fun s => mixedSeries μ D hω u r i s y := by
    induction i with
    | zero => rw [iteratedDeriv_zero]; exact funext fun s => (he s y).symm
    | succ i ih =>
      rw [iteratedDeriv_succ, ih (Nat.le_of_succ_le hi)]
      have hI := (contDiff_nat_iff_iteratedDeriv.mp hc).2 i hi
      rw [hd i (Nat.le_of_succ_le hi)] at hI
      have hD := hd (i+1) hi
      rw [iteratedDeriv_succ, hd i (Nat.le_of_succ_le hi)] at hD
      funext s
      have hh' := (ContinuousMap.evalCLM ℝ y).hasFDerivAt.comp_hasDerivAt s (hI s).hasDerivAt
      rw [hD] at hh'
      exact hh'.deriv
  exact congrFun (hh j hj) X

end GsqgSingular.GraphKernel
