/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothMultiplier

@[expose] public section

/-!
# Real-linear regularization with conjugate feedback

Combining a pair of real components into a single complex function
works even when the two coupling strengths differ. Conjugation
reflects the Fourier variable and preserves the decay estimates.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped ComplexConjugate FourierTransform ContDiff
namespace GsqgSingular.Band.Smooth

variable {q r C D : ℝ} {f g : ℝ → ℂ}

theorem conjugate_transform (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (fun z => conj (f z)) ξ = conj (𝓕 f (-ξ)) := by
  rw [fourier_phase,fourier_phase,← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Riesz.wave,map_mul,← Complex.exp_conj,map_neg,Complex.conj_I,Complex.conj_ofReal,
    neg_neg,Complex.ofReal_mul,Complex.ofReal_neg]
  ring_nf

theorem Decays.conjugate (h : Decays f r C) : Decays (fun z => conj (f z)) r C := by
  refine ⟨h.nonneg,fun ξ => ?_⟩
  rw [conjugate_transform,Complex.norm_conj]
  simpa only [W,abs_neg] using h.bound (-ξ)

theorem Decays.add (hf : Decays f r C) (hg : Decays g r D)
    (hi : Integrable f) (hj : Integrable g) :
    Decays (fun z => f z + g z) r (C+D) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg,fun ξ => ?_⟩
  have he : 𝓕 (fun z => f z + g z) ξ = 𝓕 f ξ + 𝓕 g ξ := by
    rw [fourier_phase,fourier_phase,fourier_phase,
      ← integral_add (transform_integrable hi _) (transform_integrable hj _)]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_add _ _ _)
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (W_pos r ξ).le).trans ?_
  rw [mul_add]
  exact add_le_add (hf.bound ξ) (hg.bound ξ)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {K : Set P} {a b : P → ℝ → ℂ}

def coupled (a b : P → ℝ → ℂ) (p : P) (q k : ℝ) (f : ℝ → ℂ) (z : ℝ) :=
  a p z * potential q k f z + conj (b p z * potential q k f z)

theorem coupled_gain (ha : Family K a) (hb : Family K b) (hc : IsCompact K)
    (hq : q ∈ Ioo (0:ℝ) 1) (hr : 0 ≤ r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, ∀ k > 0, ∀ (f : ℝ → ℂ) (C : ℝ),
      Integrable f → Decays f r C →
        Integrable (coupled a b p q k f) ∧ Decays (coupled a b p q k f) (r+(1-q)) (M*C) := by
  obtain ⟨M,hM,hm⟩ := ha.potential_gain hc hq hr
  obtain ⟨N,hN,hn⟩ := hb.potential_gain hc hq hr
  refine ⟨M+N,add_nonneg hM hN,?_⟩
  intro p hp k hk f C hi hd
  obtain ⟨h₁,h₂⟩ := hm p hp k hk f C hi hd
  obtain ⟨h₃,h₄⟩ := hn p hp k hk f C hi hd
  have h₅ : Integrable (fun z => conj (b p z * potential q k f z)) :=
    memLp_one_iff_integrable.mp (memLp_one_iff_integrable.mpr h₃).star
  rw [add_mul]
  exact ⟨h₁.add h₅,h₂.add h₄.conjugate h₁ h₅⟩

theorem coupled_iterate (ha : Family K a) (hb : Family K b) (hc : IsCompact K)
    (hq : q ∈ Ioo (0:ℝ) 1) (M : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ k > 0, ∀ f : ℝ → ℂ, Integrable f →
      (∫ z, ‖f z‖) ≤ M → f =ᵐ[volume] coupled a b p q k f →
      Decays f (n*(1-q)) C := by
  induction n with
  | zero =>
    refine ⟨|M|,abs_nonneg _,fun _ _ _ _ _ _ h _ => ?_⟩
    rw [Nat.cast_zero,zero_mul]
    exact Decays.base (h.trans (le_abs_self M))
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨A,hA,h'⟩ := coupled_gain ha hb hc hq
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hq.2.le))
    refine ⟨A*C,mul_nonneg hA hC,?_⟩
    intro p hp k hk f hi hf he
    have hg := (h' p hp k hk f C hi (h p hp k hk f hi hf he)).2
    refine ⟨hg.nonneg,fun x => ?_⟩
    rw [Real.fourier_congr_ae he,Nat.cast_succ,add_mul,one_mul]
    exact hg.bound x

variable {c d : P → ℝ → ℂ}

theorem coupled_bounds (ha : Family K a) (hb : Family K b)
    (hc : Family K c) (hd : Family K d) (hK : IsCompact K)
    (hq : q ∈ Ioo (0:ℝ) 1) (M r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ k > 0, ∀ f : ℝ → ℂ, Integrable f →
      (∫ z, ‖f z‖) ≤ M → f =ᵐ[volume] coupled a b p q k f →
      Integrable (coupled c d p q k f) ∧ Decays (coupled c d p q k f) r C := by
  have hs := sub_pos.mpr hq.2
  obtain ⟨n,hn⟩ := exists_nat_gt (r/(1-q))
  obtain ⟨C,hC,h⟩ := coupled_iterate ha hb hK hq M n
  obtain ⟨A,hA,h'⟩ := coupled_gain hc hd hK hq
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hs.le)
  refine ⟨A*C,mul_nonneg hA hC,?_⟩
  intro p hp k hk f hi hf he
  obtain ⟨h₁,h₂⟩ := h' p hp k hk f C hi (h p hp k hk f hi hf he)
  exact ⟨h₁,h₂.weaken (((div_lt_iff₀ hs).mp hn).le.trans (le_add_of_nonneg_right hs.le)) le_rfl⟩

theorem coupled_regular (ha : Family K a) (hb : Family K b)
    (hc : Family K c) (hd : Family K d) (hK : IsCompact K)
    (hq : q ∈ Ioo (0:ℝ) 1) (M : ℝ) :
    ∃ D : ℕ → ℝ, ∀ p ∈ K, ∀ k > 0, ∀ f : ℝ → ℂ, Integrable f →
      (∫ z, ‖f z‖) ≤ M → f =ᵐ[volume] coupled a b p q k f →
      ∃ g : ℝ → ℂ, (g =ᵐ[volume] coupled c d p q k f) ∧ ContDiff ℝ ∞ g ∧
        ∀ n : ℕ, ∀ z : ℝ, ‖iteratedDeriv n g z‖ ≤ D n := by
  choose C _ hC using fun n : ℕ => coupled_bounds ha hb hc hd hK hq M ((n:ℝ)+2)
  refine ⟨fun n => (2*π)^n * (C n * tailMass),?_⟩
  intro p hp k hk f hi hf he
  have h₁ (n : ℕ) := hC n p hp k hk f hi hf he
  obtain ⟨h₂,h₃⟩ := reconstruct_spec (h₁ 0).1 C (fun n => (h₁ n).2)
  exact ⟨_,h₂.symm,h₃⟩

end GsqgSingular.Band.Smooth
