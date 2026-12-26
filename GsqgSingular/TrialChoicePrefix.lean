/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceRow
public import GsqgSingular.FirstProfileSeed
public import GsqgSingular.TrialAgreement

@[expose] public section

/-! # Seed, initial data and causal recovery on the same physical prefix -/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.TrialChoice
open Scales FrameChain SmoothStability StripMollify TrialInitial Causal.Observed
open TrialUpdate (Domain Entry box phased agrees)

variable {α b first c C τ c₀ m A B M : ℝ} {n : ℕ} {d : WaveBounds}
  {K H J : ℕ → ℝ} {ha : 1 < α} {hu : α < 2}
  {s : Domain α b first c C K → ℝ → Path → Prop}
  {r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop}
  {o : ℕ → Entry (Domain α b first c C K) b} {x : Domain α b first c C K}
  {g : Path} {W : ℕ → Path}

open FiniteHistory
variable {β S P D : ℝ}

theorem Row.energy_initial (h : Row ha hu B n s r M A m d H J o x g W)
    (hb : 10 ≤ b) (hf : 0 < first) (hf' : first ≤ 1)
    (hm : 1 ≤ m) (hβ : 1 ≤ β) (hM : M ≤ Q b 0 ^ β)
    (hJ : ∀ k ≤ 7, uniformBound J k ≤ b) : RecoveryEnergy.Initial β m n x W := by
  apply h.placed.initial ha hb hm hβ hJ
  · rw [h.initial]
    exact fun w hw z => (h.state.sup_four hf (left_mem_Icc.mpr (T_pos b).le) w hw z).trans hM
  · rw [h.initial]
    exact h.state.test hf hf' (left_mem_Icc.mpr (T_pos b).le)

theorem Row.true_seed (h : Row ha hu B n s r M A m d H J o x g W)
    (hf : 0 < first) (hf' : first ≤ 1) (hS : S ≤ T b) (hM : M ≤ Q b 0 ^ β)
    (hn : RecoveryEnergy.Nested ha hu B S n x (fun i => (o i).y x)) :
    RecoveryEnergy.Seed ha hu B S β n x g (UniformDecay.time (T b) g) :=
  h.state.seed ha hu hf hf' hS hM hn h.initial

/-- Observable quantities on a physical prefix. The constant in the
derivative estimate is chosen before the trial, length and clock. -/
def Observation (ha : 1 < α) (hu : α < 2) (B S k : ℝ) (n : ℕ)
    (x : Domain α b first c C K) (y : ℕ → Stage b) : Prop :=
  let F := matrix ha hu.le B (T_pos b) n x
  TrialYoung.Recovered ha hu B S n x y ∧
  ∀ i ≤ n, EqOn (y i).M (F i) (Icc 0 S) ∧ ContDiffOn ℝ ∞ (F i) (Icc 0 S) ∧
    ∀ t ∈ Icc 0 S, HasDerivWithinAt (F i) (derivWithin (F i) (Icc 0 S) t) (Icc 0 S) t ∧
      ‖derivWithin (F i) (Icc 0 S) t‖ ≤ k * Scales.H b i ^ 2

theorem observe (ha : 1 < α) (hu : α < 2) (hm : 1 ≤ m) (hD : 0 ≤ D) (hA : 1 ≤ A)
    (hc : 0 < c) (d : WaveBounds) (C P c₀ : ℝ) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ b : ℝ in atTop, ∀ {first τ S β M : ℝ} {n : ℕ} (B : ℝ)
      {K H J : ℕ → ℝ} (x : Domain α b first c C K)
      {s : Domain α b first c C K → ℝ → Path → Prop}
      {r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop}
      (o : ℕ → Entry (Domain α b first c C K) b) {g : Path} {W : ℕ → Path},
      d.good → 0 ≤ τ → τ ≤ 1 → 0 < c₀ → laws d α b c C τ c₀ →
      0 < first → first ≤ 1 → L b 0 ^ (-P) ≤ first^α →
      Projected ha hu B n s r M A m τ c₀ d H J o → agrees n o x →
      Row ha hu B n s r M A m d H J o x g W → M ≤ 2*A → M ≤ Q b 0 ^ β →
      S ≤ T b → physical ha hu n B x S →
      let y := fun i => (o i).y x
      RecoveryEnergy.Bounds ha hu B S D m n x y W →
      RecoveryEnergy.Plateaus ha hu B S n x y → RecoveryEnergy.Nested ha hu B S n x y →
      Observation ha hu B S k n x y := by
  obtain ⟨k,hk,h⟩ := TrialYoung.recover_both ha hu hm hD hA hc d C P c₀
  refine ⟨k,hk,?_⟩
  filter_upwards [h] with b hh
  intro first τ S β M n B K H J x s r o g W hd ht ht' hc₀ hl hf hf' hfa ho hx hp
    hm' hM hS hphys y hbounds hflat hn
  have hs := hp.true_seed hf hf' hS hM hn
  have hv := hh B x o hd ht ht' hc₀ hl hf hf' hfa ho hx hS hphys g _ W hs hbounds
    (fun t _ => congrFun hp.matrix t)
    (fun _ ht z => (hp.state.first_derivative (Icc_subset_Icc_right hS ht) z).trans hm')
    (hp.observed hS) hflat hn
  exact ⟨hv.1,hv.2.2⟩

end GsqgSingular.TrialChoice
