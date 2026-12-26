/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Multiplier

@[expose] public section

/-!
# Total-order derivatives as contractions

The multiplier for h scaled horizontal derivatives and j vertical
derivatives takes order m to order n provided j + n + h ≤ m. It keeps
the original time weight, the original radius and the original measure.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.Horizontal.Weights
open VerticalJet StarProduct

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {E : Set ℝ} [CompactSpace E] {m n j h : ℕ} {μ : Measure ℝ}
    (W : Weights T)

/-- The differential operator on a single frequency path. -/
def diffSymbol (E : Set ℝ) [CompactSpace E] {m n j : ℕ} (hj : j+n ≤ m)
    (h : ℕ) (k : ℝ) : C(T, Jet E m) →ₗ[ℂ] C(T, Jet E n) where
  toFun u :=
    ⟨fun t => (↑(k * W.ω t) * Complex.I)^h • derivativeCLM E m hj (u t),
      ((Complex.continuous_ofReal.comp (continuous_const.mul W.ω.continuous)
        |>.mul continuous_const).pow _).smul ((derivativeCLM E m hj).continuous.comp u.continuous)⟩
  map_add' u v := by
    apply ContinuousMap.ext
    intro t
    simp only [ContinuousMap.coe_mk, add_apply, map_add, smul_add]
  map_smul' c u := by
    apply ContinuousMap.ext
    intro t
    simp only [ContinuousMap.coe_mk, smul_apply, map_smul, RingHom.id_apply]
    exact smul_comm _ _ _

omit [CompactSpace T] in
theorem diffSymbol_apply (hj : j+n ≤ m) (h : ℕ) (k : ℝ) (u : C(T, Jet E m)) (t : T) :
    W.diffSymbol E hj h k u t =
      (↑(k * W.ω t) * Complex.I)^h • derivativeCLM E m hj (u t) := rfl

/-- Every allowed mixed derivative is a contraction. -/
def diff (E : Set ℝ) [CompactSpace E] {m n j h : ℕ} (ht : j+n+h ≤ m) :
    Multiplier W W E m n where
  act := W.diffSymbol E (by omega : j+n ≤ m) h
  continuous := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp only [diffSymbol_apply]
    exact ((Complex.continuous_ofReal.comp (continuous_fst.fst.mul
      (W.ω.continuous.comp continuous_snd)) |>.mul continuous_const).pow _).smul
      ((derivativeCLM E m (by omega : j+n ≤ m)).continuous.comp
        (continuous_fst.snd.eval continuous_snd))
  bound k u := by
    refine W.envelope_le _ _ (W.envelope_nonneg _ _) fun t => ?_
    refine le_trans ?_ (W.le_envelope k u t)
    apply mul_le_mul_of_nonneg_left _ (W.factor_pos _ _).le
    rw [diffSymbol_apply, A_smul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, abs_mul, abs_of_pos (W.ω_pos t), mul_comm |k|]
    refine le_trans ?_ (derivative_le_A (W.ω_pos t).le k (u t) (by omega : j+n ≤ m) ht)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg (W.ω_pos _).le (abs_nonneg _))
      (le_add_of_nonneg_left zero_le_one) _) (A_nonneg (W.ω_pos _).le _ _)

variable {W}

theorem diff_coeff (ht : j+n+h ≤ m) (u : W.Space μ E m) :
    ∀ᵐ k ∂μ, ∀ t : T,
      coeff ((W.diff E ht).map μ u) k t =
        (↑(k * W.ω t) * Complex.I)^h • derivativeCLM E m
          (by omega : j+n ≤ m) (coeff u k t) := by
  filter_upwards [(W.diff E ht).map_coeff u] with k hk
  intro t
  rw [hk]
  rfl

/-- Differentiation of the synthesis in the physical horizontal
coordinate agrees with the order-lowering Fourier multiplier. -/
theorem synth_diff (ht : j+n+1 ≤ m) (u : W.Space μ E m) (t : T) (x r : ℝ) :
    HasDerivAt (fun s => component E m j (synth μ (coeff u) (x + W.ω t*s) t))
      (coord E n 0 (synth μ (coeff ((W.diff E ht).map μ u)) (x + W.ω t*r) t)) r := by
  have he : slice (coeff ((W.diff E ht).map μ u)) t 0 =ᵐ[μ]
      AnalyticGraph.dX (W.ω t) (slice (coeff u) t j) := by
    filter_upwards [diff_coeff ht u] with k hk
    rw [slice, hk, pow_one, map_smul, component_eq E n (Nat.zero_le n),
      coord_derivativeCLM, AnalyticGraph.dX, slice, component_eq E m (by omega : j ≤ m)]
    rfl
  have ha := synth_congr he (x + W.ω t*r)
  rw [synth_slice (finite_coeff _).integrable, component_eq E n (Nat.zero_le n)] at ha
  rw [show coord E n 0 (synth μ (coeff ((W.diff E ht).map μ u)) (x + W.ω t*r) t) =
    _ from ha]
  exact ((finite_coeff u).slice_deriv t (by omega : j+1 ≤ m) x r).1

end GsqgSingular.Horizontal.Weights
