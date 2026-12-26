/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowFirstScale
public import GsqgSingular.OldFlowForcing
public import GsqgSingular.OldFieldRows
public import GsqgSingular.CausalObservedWind

@[expose] public section

/-!
# The exterior field as forcing for the transport comparison

No support assumption on younger layers enters this estimate. Only their
total scalar amplitude and the positive physical width are used.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Scales FrameChain LayerScale
open TrialUpdate (Trials)
open TrialWidths (TailBound younger_bound)
open TrialYoung (younger younger_even younger_continuous)
open Causal.Observed (cutoff cutoff_pos speed speed_solenoidal)
open OldField (Solenoidal rowVelocity)
open PV.Convolution (exteriorVelocity)
set_option maxRecDepth 4096

variable {α b first B c C c' C' t : ℝ} {ha : 1 < α} {hu : α < 2}
    {i n : ℕ} {W : ℕ → Schauder.Window} {z : Trials W α b first c C}
    {y : ℕ → Stage b}

theorem younger_measurable (ha : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials W α b first c C) (i : ℕ) (ht : t ∈ Icc 0 (T b)) :
    Measurable (younger ha hu.le B n z i t) := by
  have h : Continuous (younger ha hu.le B n z i t) :=
    younger_continuous ha hu.le B n i (z := fun _ : Point => z)
      (t := fun _ => (⟨t,ht⟩ : Icc 0 (T b)))
      (x := id) continuous_const continuous_const continuous_id
  exact h.measurable

theorem row_solenoidal (ha : 1 < α) (hu : α < 2) (B : ℝ) (hf : 0 < first)
    (hg : LayerScale.Growth b c' C' n (lengths y)) (hm : TailBound n z)
    (he : ∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j)
    (hi : i ≤ n) (ht : t ∈ Icc 0 (T b)) :
    Solenoidal (rowVelocity ha hu B n z y i t) := by
  have hδ := TrialWidths.positive hg hf (Nat.succ_le_succ hi) ht
  have hν := younger_bound (B := B) ha hu.le hf hg hm he hi ⟨t,ht⟩
  exact (speed_solenoidal ha hu B (T_pos b) n z i ht).add
    (OldField.solenoidal_exterior ha (mul_pos hδ (cutoff_pos _ _ _))
      ((y i).F.unit t ht) (younger_measurable ha hu B n z i ht) hν
      (younger_even ha hu.le B n z i ⟨t,ht⟩))

theorem row_forcing (ha : 1 < α) (hu : α < 2) :
    ∀ᶠ b : ℝ in atTop, ∀ {first B c C c' C' : ℝ} {n : ℕ}
      {W : ℕ → Schauder.Window} {z : Trials W α b first c C} {y : ℕ → Stage b},
      0 < first → LayerScale.Growth b c' C' n (lengths y) → TailBound n z →
      (∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j) →
      ∀ i ≤ n, ∀ t ∈ Icc 0 (T b), ∀ x,
      PV.radius (rowVelocity ha hu B n z y i t x - speed ha hu.le B (T_pos b) n z i t x) ≤
        (y i).F.δ (w b i) t * ((L b i)⁻¹)^400 := by
  obtain ⟨A,hA,hf⟩ := OldField.far_gevrey ha hu
  filter_upwards [eventually_all_L (eventually_ge_atTop (2*A)),
    exterior_small ha hu 401] with b hL hext
  intro first B c C c' C' n W z y hδ hg hm he i hi t ht x
  have hd := TrialWidths.positive hg hδ (Nat.succ_le_succ hi) ht
  have hν := younger_bound (B := B) ha hu.le hδ hg hm he hi ⟨t,ht⟩
  have h := hf hd (cutoff_pos α b i) ((y i).F.unit t ht)
    (younger_measurable ha hu B n z i ht) hν 0 x
  simp only [Nat.cast_zero,zero_sub,Real.rpow_neg_one,norm_iteratedFDeriv_zero,
    Nat.zero_add,pow_one,Nat.factorial_zero,Nat.cast_one,one_pow,mul_one,sub_zero] at h
  rw [inv_mul_le_iff₀ hd] at h
  rw [rowVelocity,Pi.add_apply,add_sub_cancel_left,← normE_eq_radius]
  refine (normE_le_norm _).trans ((mul_le_mul_of_nonneg_left h zero_le_two).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_left (hext i) (mul_nonneg zero_le_two hA.le)
  have h₂ : 2*A*((L b i)⁻¹)^401 ≤ ((L b i)⁻¹)^400 := by
    refine (mul_le_mul_of_nonneg_right (hL i) (pow_nonneg
      (inv_nonneg.mpr (L_pos b i).le) 401)).trans_eq ?_
    rw [pow_succ',← mul_assoc,mul_inv_cancel₀ (L_pos b i).ne',one_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h₁.trans h₂) hd.le)
  rw [show width b first (lengths y) (i+1) t = (y i).F.δ (w b i) t from rfl]
  ring

end GsqgSingular.OldFlow
end
