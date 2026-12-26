/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeExpansion
public import GsqgSingular.Horizontal.WeightedSeries

@[expose] public section

/-!
# Weights on distinguished inputs

Multiplication of paths by σ acts on all modes at the same time. For
σ equal to the reciprocal of a positive time allowance, the norm after
multiplication is precisely the norm with that additional allowance.
The Taylor remainder retains the product of two such multipliers.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {E : Set ℝ} [CompactSpace E]
    {m : ℕ} {a b r : ℝ}

def observations (G : Grid) (K : ℝ≥0∞) (W : Weights T) (E : Set ℝ) [CompactSpace E]
    (m : ℕ) : Series.Observations T (Space G K W E m) (Jet E m) where
  eval t i := (ContinuousMap.evalCLM ℂ t).comp (atIndex G K W E m i)
  ext h := Capped.ext fun i => ContinuousMap.ext fun t => h t i

def timeSymbol (σ : C(T, ℂ)) (E : Set ℝ) [CompactSpace E] (m : ℕ) :
    C(T, Jet E m) →ₗ[ℂ] C(T, Jet E m) where
  toFun v := ⟨fun t => σ t • v t, σ.continuous.smul v.continuous⟩
  map_add' u v := ContinuousMap.ext fun t => smul_add (σ t) (u t) (v t)
  map_smul' c u := ContinuousMap.ext fun t => smul_comm (σ t) c (u t)

omit [CompactSpace T] in
theorem timeSymbol_apply (σ : C(T, ℂ)) (v : C(T, Jet E m)) (t : T) :
    timeSymbol σ E m v t = σ t • v t := rfl

def clock (G : Grid) (K : ℝ≥0∞) (W : Weights T) (E : Set ℝ) [CompactSpace E]
    (m : ℕ) (σ : C(T, ℂ)) : Transform G K K W W E m m where
  symbol _ := timeSymbol σ E m
  cost := ‖σ‖
  nonneg := norm_nonneg _
  bound j v := by
    let V := atFreq W K (G.freq j)
    refine V.envelope_le _ _ (mul_nonneg (norm_nonneg _) (weight_nonneg _ _ _ _)) fun t => ?_
    rw [timeSymbol_apply, A_smul, mul_left_comm]
    exact mul_le_mul (σ.norm_coe_le_norm t) (V.le_envelope _ _ _)
      (mul_nonneg (V.factor_pos _ _).le (A_nonneg (W.ω_pos _).le _ _)) (norm_nonneg _)

theorem clock_coeff (σ : C(T, ℂ)) (u : Space G K W E m) (j : ℤ) (t : T) :
    coeff ((clock G K W E m σ).map u) j t = σ t • coeff u j t := by
  rw [Transform.coefficient]
  rfl

theorem clock_scalar (G : Grid) (K : ℝ≥0∞) (W : Weights T) (E : Set ℝ) [CompactSpace E]
    (m : ℕ) (σ : C(T, ℂ)) :
    (observations G K W E m).Scalar (clock G K W E m σ).map σ :=
  fun t i u => clock_coeff σ u i t

theorem clock_mul (σ τ : C(T, ℂ)) (u : Space G K W E m) :
    (clock G K W E m (σ*τ)).map u =
      (clock G K W E m σ).map ((clock G K W E m τ).map u) := by
  refine Capped.ext fun i => ContinuousMap.ext fun t => ?_
  rw [clock_coeff, clock_coeff, clock_coeff, mul_apply, mul_smul]

def reciprocal (w : C(T, ℝ)) (hw : ∀ t, 0 < w t) : C(T, ℂ) :=
  ⟨fun t => (↑(w t) : ℂ)⁻¹, (Complex.continuous_ofReal.comp w.continuous).inv₀
    (fun t => Complex.ofReal_ne_zero.mpr (hw t).ne')⟩

theorem clock_norm (w : C(T, ℝ)) (hw : ∀ t, 0 < w t) (u : Space G K W E m) :
    ‖(clock G K W E m (reciprocal w hw)).map u‖ =
    ∑' j, ⨆ t, Real.exp (W.ρ t * height K (G.freq j)) / (W.w t * w t) *
      A (W.ω t) (G.freq j) (coeff u j t) := by
  rw [norm_eq]
  refine tsum_congr fun j => iSup_congr fun t => ?_
  have he : reciprocal w hw t = (↑(w t) : ℂ)⁻¹ := rfl
  rw [clock_coeff, A_smul, he, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hw t).le]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

namespace Expansion
variable (F : Expansion G W E m b a)

/-- Locality of a single symbol can be checked before summing tuples. -/
def Local : Prop := ∀ n k (v z : Fin (n+1) → C(T, Jet E m)) t,
    (∀ i, v i t = z i t) → (F.family n).symbol k v t = (F.family n).symbol k z t

variable {F}

theorem Local.degree (h : F.Local) (n : ℕ) {t : T} {u v : Space G K W E m}
    (he : (observations G K W E m).Same t u v) :
    (observations G K W E m).Same t
      ((F.family n).operator K (fun _ => u)) ((F.family n).operator K (fun _ => v)) := by
  intro j
  have hu := (ContinuousMap.evalCLM ℂ t).hasSum ((F.family n).coefficient (fun _ => u) j)
  have hv := (ContinuousMap.evalCLM ℂ t).hasSum ((F.family n).coefficient (fun _ => v) j)
  refine hu.tsum_eq.symm.trans (Eq.trans (tsum_congr fun k => ?_) hv.tsum_eq)
  split
  · exact h n k _ _ t fun i => he (k i)
  · rfl

theorem Local.series (h : F.Local) (K : ℝ≥0∞) :
    (observations G K W E m).Local (F.series K) a := by
  intro t u v hu hv he j
  let L := (observations G K W E m).eval t j
  have hs {z : Space G K W E m} (hz : a * ‖z‖ < 1) := L.hasSum (F.hasSum hz)
  exact (hs hu).tsum_eq.symm.trans (Eq.trans (tsum_congr fun n => h.degree n he j) (hs hv).tsum_eq)

theorem Local.lipschitz (h : F.Local) (σ : C(T, ℂ)) (hr : a*r < 1)
    {u v : Space G K W E m} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖(clock G K W E m σ).map ((F.series K).sum u - (F.series K).sum v)‖ ≤
      Series.majorant (m+1) (b * 2^m * a) a r * ‖(clock G K W E m σ).map (u-v)‖ :=
  (h.series K).weighted_lipschitz (F.bounds K) (clock_scalar G K W E m σ) hr hu hv

theorem Local.nonlinear (h : F.Local) (K : ℝ≥0∞) :
    (observations G K W E m).Local (F.nonlinear K) a := by
  intro t u v hu hv he j
  let L := (observations G K W E m).eval t j
  have hs {z : Space G K W E m} (hz : a * ‖z‖ < 1) :=
    L.hasSum ((F.nonlinear K).hasSum (x := z)
      (by simpa using (F.nonlinear_bounds K).in_radius hz))
  refine (hs hu).tsum_eq.symm.trans (Eq.trans (tsum_congr fun n => ?_) (hs hv).tsum_eq)
  match n with
  | 0 => simp [Expansion.nonlinear]
  | 1 => simp [Expansion.nonlinear]
  | n+2 => exact h.degree (n+1) he j

/-- Two independent time multipliers. The other inputs only need the
smallness assumed in the underlying unmodified norm. -/
theorem Local.weighted (h : F.Local) (σ τ : C(T, ℂ)) (hr : a*r < 1)
    (x u v : Space G K W E m) (hx : ‖x‖ + (‖u‖ + ‖v‖) ≤ r) :
    let Q := (F.nonlinear K).sum
    ‖(clock G K W E m (σ*τ)).map (Q (x+u) - Q (x+v) - fderiv ℂ Q x (u-v))‖ ≤
      Series.constant m b a r *
        (‖(clock G K W E m σ).map u‖ + ‖(clock G K W E m σ).map v‖) *
        ‖(clock G K W E m τ).map (u-v)‖ := by
  intro Q
  rw [clock_mul]
  exact (h.nonlinear K).weighted_remainder (F.nonlinear_bounds K)
    (clock_scalar G K W E m σ) (clock_scalar G K W E m τ) hr hx

theorem Local.tangent (h : F.Local) (σ : C(T, ℂ)) (hr : a*r < 1)
    (x u : Space G K W E m) (hx : ‖x‖ ≤ r) :
    ‖(clock G K W E m σ).map (fderiv ℂ (F.nonlinear K).sum x u)‖ ≤
      Series.constant m b a r * ‖x‖ * ‖(clock G K W E m σ).map u‖ := by
  have hp := F.nonlinear_bounds K
  have hsmall := (mul_le_mul_of_nonneg_left hx hp.A_nonneg).trans_lt hr
  rw [FormalMultilinearSeries.fderiv_sum (hp.in_radius hsmall),
    (h.nonlinear K).first_scalar hp (clock_scalar G K W E m σ) hsmall,
    ← FormalMultilinearSeries.fderiv_sum (hp.in_radius hsmall)]
  exact hp.tangent hr rfl hx _

end Expansion
end GsqgSingular.Horizontal.Capped
