/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszProfileAdjusted

@[expose] public section

/-!
# The two real graph equations near each active point
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology ContDiff
namespace GsqgSingular.Riesz
open Band (Scales Bump density)
open GraphLevel (signedDensity)

variable {α R ε L δ k μ : ℝ} {φ f g F : ℝ → ℝ} {e : ℝ → ℂ}

theorem signed_nonzero (he : ε ≤ 1/10) (p : Bump ε φ) :
    ∀ᵐ t ∂density φ, signedDensity φ t ≠ 0 := by
  have hm : Measurable (fun z => ENNReal.ofReal (φ z ^ 2)) :=
    (p.smooth.continuous.pow 2).measurable.ennreal_ofReal
  rw [density,ae_withDensity_iff hm]
  refine Eventually.of_forall fun t ht => ?_
  simp only [ne_eq,ENNReal.ofReal_eq_zero,not_le,sq_pos_iff] at ht
  have hp : 0 < t := lt_of_not_ge fun h => ht (p.left_zero he h)
  rw [signedDensity,p.left_zero he (neg_nonpos.mpr hp.le),sq (0:ℝ),zero_mul,sub_zero]
  exact pow_ne_zero _ ht

def LocalAction (φ : ℝ → ℝ) (α L k μ : ℝ) (F f g : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂density φ, foldedAction α L k F =ᶠ[𝓝 t] fun z => (shear φ α L * f) z + μ*g z

theorem graphIdentity.local_actions (H : graphIdentity φ α L k (k*μ) e)
    (s : Scales (α-1) R ε) (p : Bump ε φ) (hL : 10 < L) (hk : 0 < k)
    (hc : ContDiff ℝ ∞ e) :
    LocalAction φ α L k μ (fun z => (graphDensity φ L e z).re) (fun z => (e z).re)
      (fun z => (e z).im) ∧
    LocalAction φ α L k (-μ) (fun z => (graphDensity φ L e z).im) (fun z => (e z).im)
      (fun z => (e z).re) := by
  have ha : 1 < α := by linarith [s.exponent.1]
  have hu : α < 2 := by linarith [s.exponent.2]
  have hd := graphDensity_smooth hL s.thin p (graphProduct_smooth p hc)
  have hp := graphDensity_periodic φ L e
  have h (z : ℝ) (hz : signedDensity φ z ≠ 0) :
      profileMode α L k (graphDensity φ L e) z = divider φ α L μ z * e z := by
    rw [← graphPotential_eq hL s.thin p]
    apply mul_left_cancel₀ (show (Complex.I:ℂ)*k ≠ 0 from
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne'))
    have hh := H z hz
    unfold divider
    push_cast at hh
    linear_combination -hh + (k:ℂ)*(μ:ℂ)*e z * Complex.I_sq
  unfold LocalAction
  rw [← modeRe_eq ha hu (by linarith) hk.ne' hp hd.continuous,
    ← modeIm_eq ha hu (by linarith) hk.ne' hp hd.continuous]
  constructor <;> filter_upwards [signed_nonzero s.thin p] with t ht <;>
    filter_upwards [(GraphLevel.signedDensity_smooth p).continuous.continuousAt.eventually_ne ht]
      with z hz <;>
    simp only [modeRe,modeIm,h z hz,divider,Pi.mul_apply,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im] <;> ring

theorem LocalAction.derivative (h : LocalAction φ α L k μ F f g)
    (hU : ContDiff ℝ ∞ (shear φ α L)) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (j : ℕ) :
    ∀ᵐ t ∂density φ, iteratedDeriv j (foldedAction α L k F) t =
      shear φ α L t * iteratedDeriv j f t + crossJet (shear φ α L) f j t +
      μ * iteratedDeriv j g t := by
  have hf' : ContDiff ℝ j (shear φ α L * f) := (hU.mul hf).of_le (by simp)
  have hg' : ContDiff ℝ j (fun z => μ*g z) := (contDiff_const.mul hg).of_le (by simp)
  filter_upwards [h] with t ht
  rw [ht.iteratedDeriv_eq j,iteratedDeriv_fun_add hf'.contDiffAt hg'.contDiffAt,
    iteratedDeriv_const_mul_field,crossJet]
  ring

theorem shear_price [IsProbabilityMeasure (density φ)] (s : Scales (α-1) R ε) (p : Bump ε φ)
    (j : ℕ) : ∃ A > 0, ∀ L, 10*π < L → ∀ i ≤ j, ∀ z ∈ Band.I ε,
      |iteratedDeriv i (shear φ α L) z| ≤ A := by
  have ha : 1 < α := by linarith [s.exponent.1]
  have hu : α < 2 := by linarith [s.exponent.2]
  have hc := p.shear_smooth s.exponent
  let B := fun i => 20 * Cboth α (i+1) * (2*π)^(α+1)
  obtain ⟨A,hA,hh⟩ := compact_jet_price hc ε j
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.range (j+1)) B
    Finset.nonempty_range_add_one
  have hB (i : ℕ) : 0 < B i := by
    have hp := Cboth_pos ha hu (i+1)
    unfold B
    positivity
  refine ⟨A+B i,add_pos hA (hB i),fun L hL m hm z hz => ?_⟩
  have hL' : 10 < L := by linarith [two_le_pi]
  have hδ : 0 < 2*π/L := div_pos two_pi_pos (by linarith)
  have hU := shear_smooth ha hu hL' hδ (div_mul_cancel₀ _ (by linarith)) s.thin p
  have hv : |z| ≤ 3 := abs_le.mpr ⟨by linarith [hz.1,s.thin],by linarith [hz.2,s.thin]⟩
  have h₁ := shearError_bound ha hu (by linarith [s.thin] : ε ≤ 1/4) p.profile hL hv m
  have h₂ : |iteratedDeriv m (shearError (density φ) α L) z| ≤ B i := by
    apply (le_add_of_nonneg_right (abs_nonneg _)).trans (h₁.trans _)
    exact (mul_le_of_le_one_right (hB m).le
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))).trans
        (hi m (Finset.mem_range.mpr (by omega)))
  change |iteratedDeriv m (shear φ α L - Band.U (density φ) (α-1)) z| ≤ B i at h₂
  rw [iteratedDeriv_sub (show ContDiff ℝ m (shear φ α L) from hU.of_le (by simp)).contDiffAt
    (show ContDiff ℝ m (Band.U (density φ) (α-1)) from hc.of_le (by simp)).contDiffAt] at h₂
  have h₃ := hh m hm z hz
  rw [abs_le] at h₂ h₃ ⊢
  constructor <;> linarith only [h₂.1,h₂.2,h₃.1,h₃.2]

end GsqgSingular.Riesz
