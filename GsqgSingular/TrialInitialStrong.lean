/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialInitialReady

@[expose] public section

/-! # Eighth derivatives of the initial global error -/

noncomputable section
open Set Filter Real
namespace GsqgSingular.TrialInitial
open StripMollify Scales GlobalEnergy RecoveryEnergy.Geometry

variable {α b R ε δ : ℝ} {W : Field} {J : ℕ → ℝ} {k i : ℕ}

theorem nine_budget (J : ℕ → ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ k ≤ 9, uniformBound J k ≤ b := by
  obtain ⟨j,_,hm⟩ := Finset.exists_max_image (Finset.range 10) (uniformBound J)
    ⟨0,by decide⟩
  filter_upwards [eventually_ge_atTop (uniformBound J j)] with b hb
  intro k hk
  exact (hm k (Finset.mem_range.mpr (by omega))).trans hb

theorem eventually_nine (H : ℕ → ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ (i : ℕ) (J : ℕ → ℝ) (V : Field),
      High (L b i) H J V → Bounded 9 V J := by
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (H 9)] with b hb hH
  intro i J V h
  apply h 9
  refine le_trans ?_ ((L_strictMono hb).monotone (Nat.zero_le i))
  rw [L_zero]
  linarith [add_one_le_exp b]

theorem strong_absorb (hb : 1 ≤ b) (hk : 1 ≤ k) (i : ℕ)
    {A : ℝ} (hA : A ≤ b) : A*blur b k i ≤ exp (-90*Q b (i+1)^k) := by
  have hq : b ≤ Q b (i+1)^k := (Qlarge hb (i+1)).trans
    (le_self_pow₀ (one_le_Q _ _) (Nat.ne_of_gt hk))
  have ha : A ≤ exp (110*Q b (i+1)^k) := by
    linarith [add_one_le_exp (110*Q b (i+1)^k)]
  refine (mul_le_mul_of_nonneg_right ha (blur_pos b k i).le).trans_eq ?_
  rw [blur,rpow_natCast,← exp_add]
  congr 1
  ring

theorem strong (hb : 1 ≤ b) (hk : 1 ≤ k)
    (hJ : ∀ j ≤ 9, uniformBound J j ≤ b)
    (a : Fit (extent α b i) (blur b k i) (w b i))
    (h : Slice W) (H : Bounded 9 W J) :
    SupBound (w b i) 8 (lift (extent α b i) (w b i) W - (pack a h).val)
      (exp (-90*Q b (i+1)^k)) := by
  have he := pack_error (m := 8) a h H
    (fun j hj => strong_absorb hb hk i (hJ (j+1) (by omega)))
  have h₁ := (lift_reg a h H.1).mono (by decide : 8 ≤ 9)
  have h₂ := FinReg.of_smooth (pack a h).regular 8
  intro u hu x
  have hv := he u hu x
  rw [h₂.sub_jet h₁ _ hu,Pi.sub_apply] at hv
  rw [h₁.sub_jet h₂ _ hu,Pi.sub_apply,abs_sub_comm]
  exact hv

end GsqgSingular.TrialInitial
