/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialInitialJets
public import GsqgSingular.TrialInterior
public import GsqgSingular.OldFlowCost
public import GsqgSingular.RecoveryEnergyCosts
public import GsqgSingular.GlobalEnergyTransport

@[expose] public section

/-! # A common initial error budget for every finite row -/

noncomputable section
open Set Real Filter
open scoped ContDiff Topology
namespace GsqgSingular.TrialInitial
open Scales StripMollify GlobalEnergy RecoveryEnergy.Geometry

variable {α b β m : ℝ} {W : Field} {C : ℕ → ℝ} {i : ℕ}

def extent (α b : ℝ) (i : ℕ) : ℝ := OldFlow.bareRadius α (L b i) (Q b (i+1))

def blur (b m : ℝ) (i : ℕ) : ℝ := exp (-200 * Q b (i+1)^m)

theorem extent_lower (α : ℝ) (hb : 10 ≤ b) (i : ℕ) :
    10*localWidth α b i ≤ extent α b i := by
  have hq := hb.trans (Qlarge (by linarith) (i+1))
  change 10*_ ≤ localWidth α b i * Q b (i+1)^1000
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hq.trans (le_self_pow₀ (one_le_Q _ _) (by decide)))
    (localWidth_pos _ _ _).le

theorem base_le (ha : 1 < α) (b : ℝ) (i : ℕ) : 1 ≤ localWidth α b i := by
  have := zero_lt_one.trans ha
  exact one_le_exp (by positivity)

theorem blur_pos (b m : ℝ) (i : ℕ) : 0 < blur b m i := exp_pos _

theorem fits (ha : 1 < α) (hm : 1 ≤ m) :
    ∀ᶠ b : ℝ in atTop, ∀ i, Fit (extent α b i) (blur b m i) (w b i) := by
  filter_upwards [eventually_ge_atTop (10:ℝ),TrialYoung.box_inside_uniform α 1000] with b hb h
  intro i
  have hr : 2 ≤ extent α b i := by linarith [extent_lower α hb i,base_le ha b i]
  have hq := one_le_rpow (one_le_Q b (i+1)) (zero_le_one.trans hm)
  refine ⟨hr,?_,w_pos _ _,blur_pos _ _ _,?_⟩
  · have hs : 4*w b i*extent α b i ≤ 1 := h i
    linarith
  · rw [blur,show -200 * Q b (i+1)^m = -(200 * Q b (i+1)^m) by ring,
      exp_neg,inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num)
      (by linarith [add_one_le_exp (200*Q b (i+1)^m)])

theorem zone_le (ha : 1 < α) (hu : α < 2) (b : ℝ) (i : ℕ) :
    localZone α b i ≤ localWidth α b i := by
  unfold localZone
  apply le_trans (rpow_le_rpow_of_exponent_le (cutoff_one ha hu b i) (by norm_num : (3/4:ℝ) ≤ 1))
  rw [rpow_one,localCut]
  exact (rpow_le_rpow_of_exponent_le (base_le ha b i) (by linarith : 1-(α-1)/20 ≤ 1)).trans_eq
    (rpow_one _)

theorem inner_jet (ha : 1 < α) (hb : 10 ≤ b)
    (a : Fit (extent α b i) (blur b m i) (w b i))
    (h : Slice W) (u : Word) {x : Point} (hx : x ∈ RecoveryEnergy.central α b i) :
    jet 1 u (frame (w b i) (MovingFrame.rotation (1,0))
      (lift (extent α b i) (w b i) W) - W) x = 0 := by
  have h₀ : ‖x‖ ≤ 2 * localWidth α b i := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (abs_le.mpr ⟨hx.1.1,hx.2.1⟩) (abs_le.mpr ⟨hx.1.2,hx.2.2⟩)
  have h₁ : ‖x‖ < extent α b i / 2 := by
    linarith [extent_lower α hb i,base_le ha b i]
  by_contra hn
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) (jet_supported hn)
  filter_upwards [continuous_norm.continuousAt (gt_mem_nhds h₁)] with z hz
  have he : MovingFrame.rotation (1,0) z = z := by simp [MovingFrame.rotation_apply]
  change lift (extent α b i) (w b i) W (w b i • MovingFrame.rotation (1,0) z) - W z = 0
  rw [he,lift_inside a h (show ‖z‖ < extent α b i/2 from hz).le,sub_self]

theorem absorb (hb : 1 ≤ b) (hm : 1 ≤ m) (i : ℕ)
    {A : ℝ} (hA : A ≤ b) : A*blur b m i ≤ exp (-80*Q b (i+1)^m) := by
  have hq := Qlarge hb (i+1)
  have hM : b ≤ Q b (i+1)^m := by
    simpa only [rpow_one] using
      (show b ≤ Q b (i+1) ^ (1:ℝ) from by rwa [rpow_one]).trans
        (rpow_le_rpow_of_exponent_le (one_le_Q _ _) hm)
  have ha : A ≤ exp (120*Q b (i+1)^m) := by
    linarith [add_one_le_exp (120*Q b (i+1)^m)]
  refine (mul_le_mul_of_nonneg_right ha (blur_pos b m i).le).trans_eq ?_
  rw [blur,← exp_add]
  congr 1
  ring

theorem seven_budget (C : ℕ → ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ k ≤ 7, uniformBound C k ≤ b := by
  obtain ⟨j,_,hm⟩ := Finset.exists_max_image (Finset.range 8) (uniformBound C)
    ⟨0,by decide⟩
  filter_upwards [eventually_ge_atTop (uniformBound C j)] with b hb
  intro k hk
  exact (hm k (Finset.mem_range.mpr (by omega))).trans hb

theorem one_layer (ha : 1 < α) (hb : 10 ≤ b) (hm : 1 ≤ m) (hβ : 1 ≤ β)
    (hC : ∀ k ≤ 7, uniformBound C k ≤ b)
    (a : Fit (extent α b i) (blur b m i) (w b i)) (h : Slice W) (H : Bounded 7 W C) :
    let G := lift (extent α b i) (w b i) W
    let M := Q b (i+1)^m
    FinReg 7 G ∧ SupBound (w b i) 7 G (Q b (i+1)^β) ∧
    SupBound (w b i) 6 ((pack a h).val - G) (exp (-80*M)) ∧
    ContDiff ℝ (4:ℕ) W ∧
    (∀ v : Word, v.length ≤ 4 → ∀ x ∈ RecoveryEnergy.central α b i,
      |jet 1 v (frame (w b i) (MovingFrame.rotation (1,0)) G - W) x| ≤
        exp (-100*M)) ∧ (∀ x ∈ TrialGap.test, W x = 0) := by
  have hb' : 1 ≤ b := by linarith
  refine ⟨lift_reg a h H.1,lift_sup a h H ?_,pack_error a h H ?_,
    (H.mono (by decide : 4 ≤ 7)).1,?_,?_⟩
  · intro k hk
    exact (hC k hk).trans ((Qlarge hb' (i+1)).trans
      (by simpa using rpow_le_rpow_of_exponent_le (one_le_Q b (i+1)) hβ))
  · intro k hk
    exact absorb hb' hm i (hC (k+1) (by omega))
  · intro u _ x hx
    rw [inner_jet ha hb a h u hx,abs_zero]
    exact (exp_pos _).le
  · intro x hx
    exact h.vanish x ((show (23:ℝ)/20 ≤ 3/2 by norm_num).trans (hx.2.1.trans (le_abs_self _)))

end GsqgSingular.TrialInitial
