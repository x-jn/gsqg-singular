/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothMomentGain
public import GsqgSingular.BandSmoothJet

@[expose] public section

/-!
# Sharp iteration count for smooth localized potentials

The initial negative order can be chosen strictly below minus one
half. Each factor raises the order by exactly 1-q. The multiplier
and frequency may change between any two steps. The uniform norm
bound depends on the order, the length and the compact family.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped FourierTransform ContDiff
namespace GsqgSingular.Band.Smooth

variable {q r C : ℝ} {f : ℝ → ℂ} {m : ℕ}

theorem Moment.restore (h : Moment f m C) :
    f =ᵐ[volume] reconstruct f ∧ ContDiff ℝ m (reconstruct f) ∧
    ∀ n ≤ m, ∀ x : ℝ, ‖iteratedDeriv n (reconstruct f) x‖ ≤ (2*π)^n * C := by
  have hf := h.integrable
  have H (n : ℕ) (hn : n ≤ m) :
      Integrable (fun z => ‖z‖^n * ‖𝓕 f z‖) ∧ (∫ z, ‖z‖^n * ‖𝓕 f z‖) ≤ C := by
    have hu (z : ℝ) : ‖z‖^n * ‖𝓕 f z‖ ≤ W m z * ‖𝓕 f z‖ := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (W_mono (Nat.cast_le.mpr hn) z))
        (norm_nonneg _)
      rw [W,rpow_natCast,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg z) (le_add_of_nonneg_left zero_le_one) _
    have hh := continuous_fourier_of_integrable hf
    have hi : Integrable (fun z => ‖z‖^n * ‖𝓕 f z‖) := by
      refine h.finite.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact hu z
    exact ⟨hi,(integral_mono hi h.finite hu).trans h.bound⟩
  have hi : Integrable (𝓕 f) := by
    apply (integrable_norm_iff (continuous_fourier_of_integrable hf).aestronglyMeasurable).mp
    simpa only [pow_zero,one_mul] using (H 0 (Nat.zero_le _)).1
  refine ⟨inverse_ae hf hi,?_⟩
  rw [reconstruct,Real.fourierInv_eq_fourier_comp_neg]
  have h₁ (n : ℕ) (hn : (n:ℕ∞) ≤ m) :
      Integrable (fun x : ℝ => ‖x‖ ^ n * ‖𝓕 f (-x)‖) := by
    simpa only [norm_neg] using (H n (Nat.cast_le.mp hn)).1.comp_neg
  have h₂ (n : ℕ) (hn : (n:ℕ∞) ≤ m) :
      Integrable (fun x : ℝ => x^n • 𝓕 f (-x)) := by
    refine (integrable_norm_iff (by have := continuous_fourier_of_integrable hf; fun_prop)).mp ?_
    simpa only [norm_smul,norm_pow] using h₁ n hn
  refine ⟨?_,fun n hn x => ?_⟩
  · simpa using Real.contDiff_fourier (N := (m:ℕ∞)) h₁
  rw [Real.iteratedDeriv_fourier (N := (m:ℕ∞)) h₂ (Nat.cast_le.mpr hn)]
  refine (Real.norm_fourier_le_integral_norm _ x).trans ?_
  have he : (∫ v : ℝ, ‖v‖ ^ n * ‖𝓕 f (-v)‖) = ∫ v : ℝ, ‖v‖ ^ n * ‖𝓕 f v‖ := by
    simpa only [norm_neg] using integral_neg_eq_self (fun v : ℝ => ‖v‖ ^ n * ‖𝓕 f v‖) volume
  have hh := mul_le_mul_of_nonneg_left (H n hn).2 (by positivity : 0 ≤ (2*π)^n)
  rw [← he,← integral_const_mul] at hh
  refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun v => ?_))) hh
  simp [norm_pow,mul_pow,mul_assoc,abs_of_nonneg pi_nonneg]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {K : Set P} {a : P → ℝ → ℂ}

def chain (a : P → ℝ → ℂ) (q : ℝ) (p : ℕ → P) (k : ℕ → ℝ) (f : ℝ → ℂ) :
    ℕ → ℝ → ℂ
  | 0 => f
  | n+1 => fun z => a (p n) z * potential q (k n) (chain a q p k f n) z

theorem Family.chain_moment (ha : Family K a) (hc : IsCompact K)
    (hq : q ∈ Ioo (0:ℝ) 1) (r : ℝ) (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (p : ℕ → P) (k : ℕ → ℝ),
      (∀ i < n, p i ∈ K) → (∀ i < n, 0 ≤ k i) →
      ∀ (f : ℝ → ℂ) (C : ℝ), Moment f r C →
        Moment (chain a q p k f n) (r + n*(1-q)) (D*C) := by
  induction n with
  | zero =>
    refine ⟨1,zero_le_one,?_⟩
    intro _ _ _ _ f C hf
    simpa only [chain,Nat.cast_zero,zero_mul,add_zero,one_mul] using hf
  | succ n ih =>
    obtain ⟨D,hD,hd⟩ := ih
    obtain ⟨A,hA,he⟩ := ha.moment_gain hc hq (r+n*(1-q))
    refine ⟨A*D,mul_nonneg hA hD,?_⟩
    intro p k hp hk f C hf
    have h₁ := hd p k (fun i hi => hp i (Nat.lt_succ_of_lt hi))
      (fun i hi => hk i (Nat.lt_succ_of_lt hi)) f C hf
    have h₂ := he _ (hp n (Nat.lt_succ_self _)) _ (hk n (Nat.lt_succ_self _)) _ _ h₁
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,mul_assoc A D C]
    exact h₂

theorem Family.sharp_gain (ha : Family K a) (hc : IsCompact K)
    (hq : q ∈ Ioo (0:ℝ) 1) {m n : ℕ} (hn : (m:ℝ)+1/2 < n*(1-q)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (p : ℕ → P) (k : ℕ → ℝ),
      (∀ i < n, p i ∈ K) → (∀ i < n, 0 ≤ k i) →
      ∀ (f : ℝ → ℂ) (C : ℝ) (h₂ : MemLp f 2), Integrable f →
        (∫ z, ‖f z‖) ≤ C → ‖h₂.toLp f‖ ≤ C →
        let F := chain a q p k f n
        Integrable F ∧ (F =ᵐ[volume] reconstruct F) ∧ ContDiff ℝ m (reconstruct F) ∧
          ∀ j ≤ m, ∀ z, ‖iteratedDeriv j (reconstruct F) z‖ ≤ (2*π)^j * (D*C) := by
  let r := (m:ℝ) - n*(1-q)
  have hr : r < -(1:ℝ)/2 := by unfold r; linarith
  obtain ⟨D,hD,hd⟩ := ha.chain_moment hc hq r n
  have hs : 0 ≤ startCost r hr := by unfold startCost; positivity
  refine ⟨D*startCost r hr,mul_nonneg hD hs,?_⟩
  intro p k hp hk f C h₂ hi h₁ h₂'
  have he := hd p k hp hk _ _ (Moment.initial hr hi h₂ h₁ h₂')
  rw [show r + n*(1-q) = (m:ℝ) from sub_add_cancel _ _,← mul_assoc] at he
  exact ⟨he.integrable,he.restore⟩

end GsqgSingular.Band.Smooth
