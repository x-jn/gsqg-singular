/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyBasic
public import GsqgSingular.RecoveryEnergyGap

@[expose] public section

/-!
# Exact comparison on the first strip

The common exterior is the true younger velocity. The energy argument uses
only continuous time derivatives and smooth spatial slices of the model.
The Wiener integral involves the actual advected scalar.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

open GlobalEnergy UniformDecay FourierDeriv EnergyUnique

variable {α a S : ℝ} {q W Y p r : Field}

/-- A common exterior cancels with the transport of the error. -/
theorem shared_exterior (hα : 1 < α) (hu : α ≤ 2) (ha : 0 ≤ a)
    (hq : SmoothPeriodic q) (hW : SmoothPeriodic W) (hY : SmoothPeriodic Y)
    (hr : Continuous r)
    (h : ∀ x, r x + fderiv ℝ q x (active α a (Synthesis.velocity α Y) q x) -
      fderiv ℝ W x (active α a (Synthesis.velocity α Y) W x) = 0) :
    (∫ x in cell, 2 * (q x - W x) * r x) ≤
      a * ((2-α) * (wiener α q).toReal) * EnergyUnique.energy q W := by
  let X := Synthesis.velocity α Y
  let v := active α a X W
  have hv : ContDiff ℝ 1 v := ((Synthesis.velocity_smooth hu hY).add
    (contDiff_const.smul (Synthesis.velocity_smooth hu hW))).of_le (by simp)
  have hp : Periodic v := by
    intro x k
    simp only [v,active,X,Pi.add_apply,Pi.smul_apply,Synthesis.velocity_periodic α Y x k,
      Synthesis.velocity_periodic α W x k]
  have hd := active_divergence hu hW (Synthesis.velocity_smooth hu hY)
    (divergence_free ((Synthesis.velocity_smooth hu hY).of_le (by simp))
      (Synthesis.velocity_periodic _ _) (Synthesis.velocity_law hu hY)) a
  have he := sub_reg hq hW
  have hm : ContDiff ℝ 1 (q-W) := he.1.of_le (by simp)
  have hz := transport_cancellation hm he.2 hv hp hd
  have hi : IntegrableOn (fun x => 2 * (q-W) x * fderiv ℝ (q-W) x (v x)) cell :=
    ((continuous_const.mul hm.continuous).mul
      ((hm.continuous_fderiv (by simp)).clm_apply hv.continuous)).continuousOn.integrableOn_compact
        Gradient.cell_compact
  have hi' : IntegrableOn (fun x => 2 * (q x - W x) * r x) cell :=
    ((continuous_const.mul hm.continuous).mul hr).continuousOn.integrableOn_compact
      Gradient.cell_compact
  have hc := Stability.drift_estimate hα hu he hq (Synthesis.velocity_smooth hu he)
    (Synthesis.velocity_periodic _ _) (Synthesis.velocity_law hu he)
  rw [mul_assoc a]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hc) ha)
  rw [← integral_const_mul, ← add_zero (∫ x in cell, 2 * (q x - W x) * r x), ← hz,
    ← integral_add hi' hi]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with x
  have hh := h x
  rw [fderiv_sub (hq.1.differentiable (by simp) x) (hW.1.differentiable (by simp) x),
    sub_velocity hu hq hW]
  have hdiff (p : Point) : (fderiv ℝ q x - fderiv ℝ W x) p =
      fderiv ℝ q x p - fderiv ℝ W x p := rfl
  rw [hdiff]
  simp only [v,X,active,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,
    map_add,map_sub,map_smul,smul_eq_mul] at hh ⊢
  linear_combination 2 * (q x-W x) * hh

variable {Q₁ W₁ P₁ Y₁ : Path}

/-- Uniqueness against a first-strip profile, without any bound for the
time derivative of the exterior or space-time higher derivatives of W. -/
theorem first_unique (hα : 1 < α) (hu : α ≤ 2) (ha : 0 ≤ a)
    (hq : Regular S Q₁) (hW : ∀ t ∈ Icc 0 S, SmoothPeriodic (W₁ t))
    (hY : ∀ t ∈ Icc 0 S, SmoothPeriodic (Y₁ t))
    (hw : ContinuousOn W₁.uncurry (Icc 0 S ×ˢ cell))
    (hp : ContinuousOn P₁.uncurry (Icc 0 S ×ˢ cell))
    (hP : ∀ t ∈ Ioo 0 S, ∀ x ∈ cell, HasDerivAt (fun r => W₁ r x) (P₁ t x) t)
    (hinitial : Q₁ 0 = W₁ 0)
    (htransport : ∀ t ∈ Ioo 0 S, ∀ x,
      time S Q₁ t x + fderiv ℝ (Q₁ t) x (active α a (Synthesis.velocity α (Y₁ t)) (Q₁ t) x) = 0)
    (hmodel : ∀ t ∈ Ioo 0 S, ∀ x,
      P₁ t x + fderiv ℝ (W₁ t) x (active α a (Synthesis.velocity α (Y₁ t)) (W₁ t) x) = 0)
    (hpc : ∀ t ∈ Ioo 0 S, Continuous (P₁ t)) :
    EqOn Q₁ W₁ (Icc 0 S) := by
  let E := fun t => EnergyUnique.energy (Q₁ t) (W₁ t)
  let g := fun t => a * ((2 - α) * (wiener α (Q₁ t)).toReal)
  let R : Path := fun t x => 2 * (Q₁ t x - W₁ t x) * (time S Q₁ t x - P₁ t x)
  have hsub := hq.smooth.continuousOn.mono (prod_mono_right (subset_univ cell)) |>.sub hw
  have hc : ContinuousOn E (Icc 0 S) := continuous_integral
    (F := fun t x => (Q₁ t x - W₁ t x)^2) (hsub.pow 2)
  have hg : ContinuousOn g (Icc 0 S) :=
    continuousOn_const.mul (continuousOn_const.mul (Wiener.continuousOn hα hu hq))
  have hrc : ContinuousOn R.uncurry (Icc 0 S ×ˢ cell) :=
    (continuousOn_const.mul hsub).mul
      ((hq.time_reg.smooth.continuousOn.mono (prod_mono_right (subset_univ cell))).sub hp)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 S) :
      HasDerivAt E (∫ x in cell, R t x) t := by
    refine deriv_integral (F := fun s x => (Q₁ s x - W₁ s x)^2) (D := R)
      (hsub.pow 2) hrc ?_ ht
    intro s hs x hx
    have h₁ := (hq.time_deriv (Ioo_subset_Icc_self hs) x).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    exact ((h₁.sub (hP s hs x hx)).pow 2).congr_deriv (by simp [R])
  intro t ht
  have hle : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have hgr : E t ≤ E 0 * Real.exp (∫ s in (0:ℝ)..t, g s) := by
    refine Lifetime.gronwall ht.1 (hc.mono hle) (hg.mono hle) ?_
    intro s hs
    have hr : s ∈ Ioo 0 S := ⟨hs.1,hs.2.trans_le ht.2⟩
    have hv := Ioo_subset_Icc_self hr
    refine ⟨_, hd s hr, shared_exterior (r := fun x => time S Q₁ s x - P₁ s x)
      hα hu ha (hq.slice hv) (hW s hv) (hY s hv)
      ((hq.time_reg.slice hv).1.continuous.sub (hpc s hr)) ?_⟩
    intro x
    linarith only [htransport s hr x, hmodel s hr x]
  have h0 : E 0 = 0 := by simp [E, EnergyUnique.energy,hinitial]
  rw [h0, zero_mul] at hgr
  exact eq_of_energy_zero (hq.slice ht) (hW t ht) (hgr.antisymm (EnergyUnique.energy_nonneg _ _))


variable {n : ℕ} {b first c C B β D : ℝ} {Ω : ℕ → Window}
  {z : Trials Ω α b first c C} {hα : 1 < α} {hu : α < 2}

/-- First profile in physical coordinates after removing the scalar cutoff.
Only the equation against the full younger source is required. -/
def Seed (hα : 1 < α) (hu : α < 2) (B S β : ℝ) (n : ℕ)
    (z : Trials Ω α b first c C) (W₁ P₁ : Path) : Prop :=
  (∀ t ∈ Icc 0 S, SmoothPeriodic (W₁ t)) ∧
  ContinuousOn W₁.uncurry (Icc 0 S ×ˢ cell) ∧
  ContinuousOn P₁.uncurry (Icc 0 S ×ˢ cell) ∧
  (∀ t ∈ Ioo 0 S, ∀ x ∈ cell, HasDerivAt (fun r => W₁ r x) (P₁ t x) t) ∧
  (Schauder.profile z 0).val = W₁ 0 ∧
  (∀ t ∈ Ioo 0 S, ∀ x, P₁ t x + fderiv ℝ (W₁ t) x
    (active α (Schauder.amplitude z 0)
      (Synthesis.velocity α (TrialYoung.younger hα hu.le B n z 0 t)) (W₁ t) x) = 0) ∧
  (∀ t ∈ Icc 0 S, SupBound first 4 (W₁ t) (Q b 0 ^ β)) ∧
  (∀ t ∈ Icc 0 S, ∀ x ∈ TrialGap.test,
    W₁ t (TrialGap.axes (1,0) first x) = 0)

theorem Seed.exact (hs : Seed hα hu B S β n z W₁ P₁)
    (hp : physical hα hu n B z S) (hf : 0 < first) (hS : S ≤ T b) :
    EqOn (strip hα hu.le B (T_pos b) n z 0) W₁ (Icc 0 S) := by
  obtain ⟨hW,hw,hpc,hd,h₀,hmodel,_⟩ := hs
  have hq := TorusFlow.passive_regular (TorusFlow.of_solves hp.2) hp.2.velocitySmooth
    (Schauder.profile z 0).regular
  have hY (t : ℝ) (ht : t ∈ Icc 0 S) :
      SmoothPeriodic (TrialYoung.younger hα hu.le B n z 0 t) := by
    rw [← younger_passive hp hS 0 ht]
    exact (TorusFlow.passive_regular (TorusFlow.of_solves hp.2) hp.2.velocitySmooth
      (labels_regular n 0 z 0)).slice ht
  refine (real_strip hp hS 0).trans (first_unique hα hu.le
    (RecoveryEnergy.amplitude_pos hf z 0).le hq hW hY hw hpc hd
    ((TorusFlow.passive_initial _ _).trans h₀) ?_ hmodel ?_)
  · intro t ht x
    have h := Ioo_subset_Icc_self ht
    have hv := active_split (I := Finset.range (0+1)) (F := labels n 0 z) (z := 0)
      hu.le hp.2 (Schauder.profile z 0).regular (fun k _ => labels_regular n 0 z k)
      (labels_sum (Nat.zero_le n) z) h
    dsimp only at hv
    rw [Finset.sum_range_one, younger_passive hp hS 0 h] at hv
    rw [hv]
    exact passive_equation hp.2 (Schauder.profile z 0).regular h x
  · intro t ht
    have h := Ioo_subset_Icc_self ht
    have hc : Continuous (active α (Schauder.amplitude z 0)
        (Synthesis.velocity α (TrialYoung.younger hα hu.le B n z 0 t)) (W₁ t)) :=
      (Synthesis.velocity_smooth hu.le (hY t h)).continuous.add
        (continuous_const.smul (Synthesis.velocity_smooth hu.le (hW t h)).continuous)
    exact (((hW t h).1.continuous_fderiv (by simp)).clm_apply hc).neg.congr
      (fun x => (eq_neg_of_add_eq_zero_left (hmodel t ht x)).symm)

theorem sup_jet_strict (hb : 40 ≤ b) (h : SupBound first 4 q (Q b 0 ^ β)) :
    ∀ v : Word, v.length ≤ 4 → ∀ x, |GlobalEnergy.jet first v q x| < Q b 0 ^ (β+3) / 2 := by
  intro v hv x
  refine (h v hv x).trans_lt ?_
  rw [Real.rpow_add (Q_pos _ _), lt_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact mul_lt_mul_of_pos_left ((by linarith only [large_Q hb 0] : 2 < Q b 0).trans_le
    (Real.self_le_rpow_of_one_le (one_le_Q b 0) (by norm_num))) (Real.rpow_pos_of_pos (Q_pos _ _) _)

theorem Seed.margin (hs : Seed hα hu B S β n z W₁ P₁)
    (hp : physical hα hu n B z S) (hf : 0 < first) (hS : S ≤ T b)
    (hb : 40 ≤ b) (hD : β+3 ≤ D)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    let f := strip hα hu.le B (T_pos b) n z 0 t
    JetMargin first f (Q b 0 ^ D) ∧
      (∫ x in TrialGap.test, f (TrialGap.axes (1,0) first x)^2) < 1/16 := by
  dsimp only
  rw [hs.exact hp hf hS ht]
  obtain ⟨hW,_,_,_,_,_,hbound,hzero⟩ := hs
  refine ⟨jet_margin (hW t ht) hf hD (sup_jet_strict hb (hbound t ht)),?_⟩
  have hz : (∫ x in TrialGap.test, (W₁ t (TrialGap.axes (1,0) first x))^2) =
      ∫ _ in TrialGap.test, (0:ℝ) := by
    refine setIntegral_congr_fun TrialGap.test_compact.measurableSet ?_
    intro x hx
    exact (congrArg (· ^ 2) (hzero t ht x hx)).trans (by norm_num)
  rw [hz]
  norm_num

end GsqgSingular.RecoveryEnergy
