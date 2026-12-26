/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyNesting
public import GsqgSingular.RecoveryEnergyExterior
public import GsqgSingular.RecoveryEnergyPrefix
public import GsqgSingular.CausalObservedScales

@[expose] public section

/-!
# Physical estimates for the global profile

Polynomial lower bounds on the first width enter only the verification
of width separation.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.RecoveryEnergy
open Scales LayerScale FrameChain SmoothStability SmoothLimit FiniteHistory
open Schauder (Window)
open TrialUpdate

variable {α b c C first B S k β m : ℝ} {n i : ℕ} {Ω : ℕ → Window}
  {z : Trials Ω α b first c C} {y : ℕ → Stage b} {hα : 1 < α} {hu : α < 2}
  {W : Path} {P : Division}

theorem eventual_width_separation (C P : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {first c t : ℝ} {n : ℕ} {g : Lengths},
      L b 0 ^ (-P) ≤ first → Growth b c C n g → t ∈ Icc 0 (T b) →
      ∀ j ≤ n, ∀ k < j, width b first g j t ≤ width b first g k t / 4 := by
  filter_upwards [Causal.Observed.separated C P 0] with b hh
  intro first c t n g hf hg ht j
  have hf' : 0 < first := (Real.rpow_pos_of_pos (L_pos b 0) _).trans_le hf
  induction j with
  | zero => intro _ k hk; omega
  | succ j ih =>
    intro hj k hk
    have hl : 4 ≤ 8 * H b (j+1) * Causal.Observed.globalBound b 0 (j+1) :=
      (show (4:ℝ) ≤ 8 by norm_num).trans
      ((le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 8) (one_le_H _ _)).trans
      (le_mul_of_one_le_right (mul_nonneg (by norm_num) (H_pos _ _).le)
        (Causal.Observed.one_le_globalBound le_rfl _ _)))
    have hs : width b first g (j+1) t ≤ width b first g j t / 4 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),mul_comm]
      exact (mul_le_mul_of_nonneg_right hl (hg.width hf' hj ht).le).trans (hh hf hg ht j hj)
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with he|hlt
    · subst k
      exact hs
    · have hj' := Nat.le_of_succ_le hj
      exact hs.trans ((div_le_self (hg.width hf' hj' ht).le (by norm_num)).trans
        (ih hj' k hlt))

theorem Division.bounds_of_eight (hb : 40 ≤ b) (hm : 2 ≤ m)
    (hG : ∀ l < P.N+1, ∀ t ∈ Icc 0 (P.ℓ l),
      GlobalEnergy.SupBound (span y first (t+P.τ l) (i+1)) 8 (P.G l t) (Q b (i+1) ^ β))
    (hG₀ : GlobalEnergy.FinReg 8 (P.G 0 0))
    (h₀ : GlobalEnergy.SupBound (w b i) 8 (P.G 0 0 - (Schauder.profile z (i+1)).val)
      (Real.exp (-90 * Q b (i+1) ^ m)))
    (hr : ∀ l < P.N+1, ∀ t ∈ Icc 0 (P.ℓ l),
      GlobalEnergy.SupBound (span y first (t+P.τ l) (i+1)) 6 (P.r l t)
        (Real.exp (-80 * Q b (i+1) ^ m))) :
    P.bounds m β z y i := by
  have hM := GlobalEnergy.large_budget hb hm (i+1)
  exact ⟨fun l hl t ht v hv => hG l hl t ht v (by omega),
    GlobalEnergy.initial_glue (by linarith : 0 ≤ Q b (i+1) ^ m)
      (Schauder.profile z (i+1)).regular hG₀ h₀,hr⟩


/-- Physical comparison from the actual exterior equation, local model
and two geometric conditions on the true trial. -/
theorem comparison_of_glued (hphys : physical hα hu n B z S)
    (hs : S ≤ T b) (hf : 0 < first) (hf' : first ≤ 1) (hb : 40 ≤ b)
    (hr : ∀ i, Q b (i+1) + 1/4 ≤ GlobalEnergy.testRadius α b i)
    (hi : i+1 ≤ n)
    (hwidth : ∀ s ∈ Icc 0 S, ∀ j < i+1, span y first s (i+1) ≤ span y first s j / 4)
    (hplateau : Plateaus hα hu B S n z y) (hnested : Nested hα hu B S n z y)
    (hreg : P.regular S) (hU : P.U = region α first y)
    (hG : ∀ l < P.N+1, ∀ t ∈ Ioo 0 (P.ℓ l), ∀ x ∈ central α b i, |x.2| ≤ 1/2 →
      let s := t+P.τ l
      P.G l t (TrialGap.axes (axis y (i+1) s) (span y first s (i+1)) x) = 1)
    (hdis : ∀ l < P.N+1, ∀ t ∈ Ioo 0 (P.ℓ l), ∀ j < i+1,
      ∀ x ∈ tsupport (P.G l t), ∀ x' ∉ region α first y (t+P.τ l) j,
        span y first (t+P.τ l) j / 10 ≤ PV.radius (x'-x))
    (heq : P.gluedEquation hα hu B n z y i)
    (hbnd : P.bounds m β z y i) (hglue : P.glue α first m y i W)
    (hW : ∀ s ∈ Icc 0 S, ContDiff ℝ (4:ℕ) (W s))
    (hzero : ∀ s ∈ Icc 0 S, ∀ x ∈ TrialGap.test, W s x = 0)
    (hstretch : ∀ s ∈ Icc 0 S, |stretch y i s| ≤ k * H b (i+1)) :
    Comparison hα hu B S k m β n z y i W P :=
  ⟨hreg,hnested.separated hplateau hf hf' hb hs hr hi hreg hU hwidth hG hdis,
    heq.equation hphys hs hf hi hreg.1,hbnd,hglue,hW,hzero,hstretch⟩

end GsqgSingular.RecoveryEnergy
