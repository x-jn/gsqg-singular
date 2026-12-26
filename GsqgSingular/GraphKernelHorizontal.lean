/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelSynthesis

@[expose] public section

/-!
# One horizontal derivative of the actual graph potential

At physical position X the horizontal character is exp(i·ω·k·X).
Its derivative costs one horizontal order at the chosen frequency.
The geometric series is summed after the absolute frequency integral,
uniformly in X and in both closed height intervals.
-/

noncomputable section
open MeasureTheory Set Filter
namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet

variable {μ : Measure ℝ} {m : ℕ} {ε ω α c Q y : ℝ}
  {χ p : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {f : Field}
  {u : ℝ → Jet (domain ε) m}

def gradient (α c : ℝ) (χ p : ℝ → ℝ) (ω : ℝ) (u : ℝ → Jet (domain ε) m)
    (y : ℝ) (n : ℕ) (X : ℝ) (k : Fin (n+1) → ℝ) : ℂ :=
  (↑((∑ i, k i)*ω) * Complex.I) * diagonal α c χ p ω u (ω*X,y) n k

def gradientBound (α c Q ω : ℝ) (u : ℝ → Jet (domain ε) m)
    (n : ℕ) (k : Fin (n+1) → ℝ) : ℝ :=
  (16:ℝ)^(n+1) * (c*Q*∫ z, majorant α z ∂strip) * ∏ i, A ω (k i) (u (k i))

theorem diagonal_derivative (α c : ℝ) (χ p : ℝ → ℝ) (ω : ℝ)
    (u : ℝ → Jet (domain ε) m) (y : ℝ) (n : ℕ) (X : ℝ) (k : Fin (n+1) → ℝ) :
    HasDerivAt (fun s => diagonal α c χ p ω u (ω*s,y) n k)
      (gradient α c χ p ω u y n X k) X := by
  let M := mode α c χ (fun y => (p y:ℂ)) ω k (fun i => value 0 (u (k i))) y
  let K := ∑ i, k i
  have h : HasDerivAt (fun s => K * (ω*s)) (K*ω) X := by
    simpa using (((hasDerivAt_id' X).const_mul ω).const_mul K)
  have he := (h.ofReal_comp.mul_const Complex.I).cexp.mul_const M
  convert! he using 1
  change ((↑(K*ω) * Complex.I) * (phase (K*(ω*X)) * M)) = _
  unfold phase
  ring

theorem gradient_bound (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hp : Continuous p) (hpb : ∀ y, |p y| ≤ Q) (hps : ∀ y ∉ domain ε, p y = 0)
    (hω : 0 ≤ ω) (hm : 0 < m) (hε : ε ≤ 1/10) (hy : y ∈ domain ε)
    (u : ℝ → Jet (domain ε) m) (n : ℕ) (X : ℝ) (k : Fin (n+1) → ℝ) :
    ‖gradient α c χ p ω u y n X k‖ ≤ gradientBound α c Q ω u n k := by
  let q := fun y => (p y:ℂ)
  have hq : Profile (domain ε) q Q :=
    ⟨Complex.continuous_ofReal.comp hp, by simpa [q] using hpb, fun y hy => by simp [q,hps y hy]⟩
  let M := mode α c χ q ω k (fun i => value 0 (u (k i))) y
  let C := c*Q*8^(n+1)*(∏ i, A ω (k i) (u (k i))) * ∫ z, majorant α z ∂strip
  have hbound (i : Fin (n+1)) (_ : 0+1 ≤ m) (_ : ∀ l, l ≠ i → 0+1 ≤ m) :
      P ω (k i)^1 * ‖M‖ ≤ C := by
    have h := jet_inputs (h := 1) hε hω k (fun i => u (k i)) (fun _ => 0) i hm
      (fun _ _ => hm)
    simpa only [Fintype.card_fin] using mode_bound ha hb hc hχ hχb hq h hy
  have hh := free_weight (h := 1) hω k (fun _ => 0) hm (by simp; exact hm)
    (norm_nonneg M) hbound
  simp only [Fintype.card_fin, pow_one] at hh
  rw [gradient, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg hω, mul_comm _ ω]
  change ω*|∑ i, k i| * ‖phase ((∑ i, k i)*(ω*X)) * M‖ ≤ _
  rw [norm_mul, norm_phase, one_mul]
  refine ((mul_le_mul_of_nonneg_right (show ω*|∑ i, k i| ≤ P ω (∑ i, k i) from
    le_add_of_nonneg_left zero_le_one) (norm_nonneg _)).trans hh).trans ?_
  have hQ := hq.nonneg
  have hi : 0 ≤ ∫ z, majorant α z ∂strip := integral_nonneg (majorant_nonneg _)
  have hprod : 0 ≤ ∏ i, A ω (k i) (u (k i)) :=
    Finset.prod_nonneg fun _ _ => A_nonneg hω _ _
  have hC : 0 ≤ C := by unfold C; positivity
  have hn : (↑(n+1 : ℕ) : ℝ) + 1 ≤ 2^(n+1) := by
    exact_mod_cast (show n+1+1 ≤ 2^(n+1) from Nat.lt_two_pow_self)
  refine (mul_le_mul_of_nonneg_right hn hC).trans_eq ?_
  unfold C gradientBound
  rw [show (16:ℝ)^(n+1) = 2^(n+1)*8^(n+1) by rw [← mul_pow]; norm_num]
  ring

variable [SigmaFinite μ]

theorem gradientBound_mass (α c Q : ℝ) (hu : Data μ ω u) (n : ℕ) :
    let ν := frequencies (Fin (n+1)) μ
    let B := gradientBound α c Q ω u n
    Integrable B ν ∧ (∫ k, B k ∂ν) =
      (c*Q*∫ z, majorant α z ∂strip) * (16*mass μ ω u)^(n+1) := by
  let w := fun (_ : Fin (n+1)) k => A ω k (u k)
  have hi : Integrable (fun k => ∏ i, w i (k i)) (frequencies (Fin (n+1)) μ) :=
    Integrable.fintype_prod (fun _ => hu.finite)
  refine ⟨hi.const_mul _, ?_⟩
  dsimp only [gradientBound]
  rw [integral_const_mul, integral_fintype_prod_eq_prod (E := fun _ => ℝ)
    (μ := fun _ : Fin (n+1) => μ) w]
  unfold w mass
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  ring

/-- The Jacobian in X is already included in the derivative. -/
theorem gradient_integral (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hp : Continuous p) (hpb : ∀ y, |p y| ≤ Q) (hps : ∀ y ∉ domain ε, p y = 0)
    (hu : Data μ ω u) (hω : 0 ≤ ω) (hm : 0 < m) (hε : ε ≤ 1/10)
    (hy : y ∈ domain ε) (n : ℕ) (X : ℝ) :
    let ν := frequencies (Fin (n+1)) μ
    let V := gradient α c χ p ω u y n
    Integrable (V X) ν ∧
      (∫ k, ‖V X k‖ ∂ν) ≤ (c*Q*∫ z, majorant α z ∂strip)*(16*mass μ ω u)^(n+1) ∧
      HasDerivAt (fun s => ∫ k, diagonal α c χ p ω u (ω*s,y) n k ∂ν) (∫ k, V X k ∂ν) X := by
  intro ν V
  let F := fun s => diagonal α c χ p ω u (ω*s,y) n
  have hi (s : ℝ) : Integrable (F s) ν :=
    (inversion (j := fun _ : Fin (n+1) => 0) (U := fun _ => u)
      ha hb hc hχ hχb (show Profile (domain ε) (fun y => (p y:ℂ)) Q from
        ⟨Complex.continuous_ofReal.comp hp, by simpa using hpb,
          fun t ht => by simp [hps t ht]⟩)
      hω hε (fun _ => hu) 0 (Nat.zero_le _) (fun _ _ => hm) hy (ω*s)).2.1
  have hm' : Measurable (fun k : Fin (n+1) → ℝ => (↑((∑ i, k i)*ω) * Complex.I)) := by
    fun_prop
  have hbound := gradient_bound ha hb hc hχ hχb hp hpb hps hω hm hε hy u n
  obtain ⟨hI,he⟩ := gradientBound_mass α c Q hu n
  have hV : Integrable (V X) ν := hI.mono'
    (hm'.aestronglyMeasurable.mul (hi X).aestronglyMeasurable) (Eventually.of_forall (hbound X))
  refine ⟨hV, (integral_mono hV.norm hI (hbound X)).trans_eq he, ?_⟩
  exact hasDerivWithinAt_univ.mp (derivative_within_integral (F := F) (D := V)
    convex_univ (mem_univ X) (fun s _ => hi s)
    (fun k s _ => (diagonal_derivative _ _ _ _ _ _ _ _ _ k).hasDerivWithinAt)
    (fun k s _ => hbound s k) hI)

/-- Evaluate the absolute gradient series at any X. -/
theorem gradient_summable (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hp : Continuous p) (hpb : ∀ y, |p y| ≤ Q) (hps : ∀ y ∉ domain ε, p y = 0)
    (hu : Data μ ω u) (hω : 0 ≤ ω) (hm : 0 < m) (hε : ε ≤ 1/10)
    (hy : y ∈ domain ε) (hs : mass μ ω u ≤ 1/32) (X : ℝ) :
    Summable (fun n => ∫ k, ‖gradient α c χ p ω u y n X k‖ ∂frequencies (Fin (n+1)) μ) := by
  have hb' := summable_geometric_of_lt_one
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (mass_nonneg μ hω u)) (by linarith)
  have hd := gradient_integral ha hb hc hχ hχb hp hpb hps hu hω hm hε hy
  exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun n => (hd n X).2.1) (((summable_nat_add_iff 1).mpr hb').mul_left _)

def gradientTerm (μ : Measure ℝ) (α c : ℝ) (χ p : ℝ → ℝ) (ω : ℝ)
    (u : ℝ → Jet (domain ε) m) (y : ℝ) (n : ℕ) (X : ℝ) :=
  ∫ k, gradient α c χ p ω u y n X k ∂frequencies (Fin (n+1)) μ

/-- The derivative on the physical graph is the sum of the differentiated
modes. No differentiability of f off the two components is required. -/
theorem horizontal (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c) (hK : Agrees K α c χ)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hp : Continuous p) (hpb : ∀ y, |p y| ≤ Q) (hps : ∀ y ∉ domain ε, p y = 0)
    (hu : Data μ ω u) (hω : 0 ≤ ω) (hm : 0 < m) (hε : ε ≤ 1/10)
    (hy : y ∈ domain ε) (hf : Measurable f) (hrep : Represents μ u f)
    (hs : mass μ ω u ≤ 1/32) (X : ℝ) :
    let D := fun s => GraphLevel.graphPotential K ω p f (ω*s,y)
    let V := fun n => gradientTerm μ α c χ p ω u y n X
    HasDerivAt (fun s => (D s:ℂ)) (∑' n, V n) X ∧
    HasDerivAt D (∑' n, V n).re X ∧
    HasSum V ((deriv D X : ℝ) : ℂ) := by
  intro D V
  let F (n : ℕ) (s : ℝ) := ∫ k, diagonal α c χ p ω u (ω*s,y) n k ∂frequencies (Fin (n+1)) μ
  let D₀ := GraphLevel.graphPotential K ω p 0 (0,y)
  have hsum (s : ℝ) : HasSum (fun n => F n s) ((D s - D₀:ℝ):ℂ) :=
    (synthesis (x := (ω*s,y)) ha hb hc hK hχ hχb hp hpb hps hu hω hm hε hy hf hrep hs).2.2.1
  have hd := gradient_integral ha hb hc hχ hχb hp hpb hps hu hω hm hε hy
  have hg := summable_geometric_of_lt_one
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (mass_nonneg μ hω u)) (by linarith)
  have hh : HasDerivAt (fun s => ∑' n, F n s) (∑' n, V n) X := by
    apply hasDerivAt_tsum_of_isPreconnected (g := F)
      (g' := gradientTerm μ α c χ p ω u y) (y₀ := 0)
      (((summable_nat_add_iff 1).mpr hg).mul_left (c*Q*∫ z, majorant α z ∂strip))
      isOpen_univ isPreconnected_univ
    · exact fun n s _ => (hd n s).2.2
    · exact fun n s _ => (norm_integral_le_integral_norm _).trans (hd n s).2.1
    · exact mem_univ _
    · exact (hsum 0).summable
    · exact mem_univ _
  have hD : HasDerivAt (fun s => (D s:ℂ)) (∑' n, V n) X := by
    have he : (fun s => (∑' n, F n s) + (D₀:ℂ)) = (fun s => (D s:ℂ)) := by
      funext s
      rw [(hsum s).tsum_eq, Complex.ofReal_sub, sub_add_cancel]
    rw [← he]
    exact hh.add_const _
  have hR : HasDerivAt D (∑' n, V n).re X := by
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt X hD
  refine ⟨hD, hR, ?_⟩
  have hV : Summable V := Summable.of_norm_bounded
    (((summable_nat_add_iff 1).mpr hg).mul_left (c*Q*∫ z, majorant α z ∂strip))
    (fun n => (norm_integral_le_integral_norm _).trans (hd n X).2.1)
  rw [hR.deriv, ← hD.unique hR.ofReal_comp]
  exact hV.hasSum

/-- Quantitative quadratic error after removing the first Fourier term
from the physical derivative. -/
theorem horizontal_error (ha : 1 < α) (hb : α < 2) (hc : 0 ≤ c) (hK : Agrees K α c χ)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hp : Continuous p) (hpb : ∀ y, |p y| ≤ Q) (hps : ∀ y ∉ domain ε, p y = 0)
    (hu : Data μ ω u) (hω : 0 ≤ ω) (hm : 0 < m) (hε : ε ≤ 1/10)
    (hy : y ∈ domain ε) (hf : Measurable f) (hrep : Represents μ u f)
    (hs : mass μ ω u ≤ 1/32) (X : ℝ) :
    let D := fun s => GraphLevel.graphPotential K ω p f (ω*s,y)
    ‖((deriv D X : ℝ):ℂ) - gradientTerm μ α c χ p ω u y 0 X‖ ≤
      (c*Q*∫ z, majorant α z ∂strip)*(16*mass μ ω u)^2*(1-16*mass μ ω u)⁻¹ := by
  intro D
  have hsum := (horizontal ha hb hc hK hχ hχb hp hpb hps hu hω hm hε hy hf hrep hs X).2.2
  let R := 16*mass μ ω u
  let C := c*Q*∫ z, majorant α z ∂strip
  let V := fun n => gradientTerm μ α c χ p ω u y n X
  have hh : HasSum (fun n => V (n+1)) (((deriv D X : ℝ):ℂ) - V 0) := by
    simpa [V] using (hasSum_nat_add_iff' 1).mpr hsum
  have hg := (hasSum_geometric_of_lt_one (show 0 ≤ R from
    mul_nonneg (by norm_num) (mass_nonneg μ hω u)) (by unfold R; linarith)).mul_left (C*R^2)
  have hd := gradient_integral ha hb hc hχ hχb hp hpb hps hu hω hm hε hy
  refine hh.norm_le_of_bounded hg ?_
  intro n
  refine (norm_integral_le_integral_norm _).trans ((hd (n+1) X).2.1.trans_eq ?_)
  unfold C R
  ring

end GsqgSingular.GraphKernel
