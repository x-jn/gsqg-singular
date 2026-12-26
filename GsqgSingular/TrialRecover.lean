/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialInterior
public import GsqgSingular.TrialWidthsOld
public import GsqgSingular.RecoveryEnergyNesting
public import GsqgSingular.RecoveryEnergySource

@[expose] public section

/-! # Removing the projections on a nested physical prefix -/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.TrialYoung
open SmoothStability FiniteHistory LayerScale Scales FrameChain MovingFrame
open TrialUpdate (Trials axis axis_unit)
open Causal.Observed (matrix cutoff)
open Causal.Exterior (box within)
open RecoveryEnergy (Plateaus Nested span horizontal test_lower)

variable {α b first c C c' C' t S B : ℝ} {W : ℕ → Schauder.Window}
  {ha : 1 < α} {hu : α < 2} {n i : ℕ} {y : ℕ → Stage b} {z : Trials W α b first c C}

theorem fixed_square (h : Plateaus ha hu B S n z y)
    (hf : 0 < first) (hf' : first ≤ 1) (hb : 40 ≤ b)
    (hs : S ≤ T b) (ht : t ∈ Icc 0 S) (hi : i ≤ n) :
    ∀ x ∈ OldField.rectangle (axis y i t) (span y first t i / 2) (span y first t i / 2),
      strip ha hu.le B (T_pos b) n z i t x = 1 := by
  have ht' := Icc_subset_Icc_right hs ht
  have hd : 0 < span y first t i := width_pos hf (fun j _ => (y j).F.positive _ ht')
  have hr : 1/2 ≤ horizontal α b first i := by
    cases i with
    | zero =>
      rw [horizontal,le_div_iff₀ hf]
      linarith [Real.pi_pos]
    | succ j => exact (by norm_num : (1/2:ℝ) ≤ 2).trans (test_lower ha hu hb j)
  exact radial_plateau (axis_unit y i ht') hd hr (h t ht i hi)

theorem seed_cut (hn : Nested ha hu B S n z y) (ht : t ∈ Icc 0 S) :
    EqOn (initialData ha hu.le B n (1/16) z t) (younger ha hu.le B n z 0 t) cell ∧
    Synthesis.velocity α (initialData ha hu.le B n (1/16) z t) =
      Synthesis.velocity α (younger ha hu.le B n z 0 t) := by
  have hs : ∀ x ∈ cell, younger ha hu.le B n z 0 t x ≠ 0 →
      |x.2| ≤ 2*(1/16)*first := fun x hx hn' => (hn.1 t ht x hx hn').trans_eq (by ring)
  exact ⟨RecoveryEnergy.source_eqOn (hu := hu) hs, RecoveryEnergy.source_velocity (hu := hu) hs⟩

def largeBox (α b : ℝ) (i : ℕ) := StripTimes.width α (L b i) * Q b (i+1)^1000

def Recovered (ha : 1 < α) (hu : α < 2) (B S : ℝ) (n : ℕ)
    (z : Trials W α b first c C) (y : ℕ → Stage b) : Prop :=
  ∀ i < n, ∀ t ∈ Icc 0 S,
    let p := y i
    let F := movingData ha hu.le B n i z p t
    ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
    F = (p.F.A (w b i) t ⁻¹' cell).indicator (translated ha hu.le B n i z p t) ∧
    EqOn F (translated ha hu.le B n i z p t) (p.F.A (w b i) t ⁻¹' cell) ∧
    ∀ V : Velocity, fixedOn α (StripTimes.width α (L b i)) (cutoff α b i) (largeBox α b i)
      (T b) (outer ha hu B n i (cutoff α b i) z p) V →
    ∀ v, EqOn (within (largeBox α b i) v (V t))
      (within (largeBox α b i) v (outer ha hu B n i (cutoff α b i) z p t))
      (box (largeBox α b i))

theorem recovered_eventually (ha : 1 < α) (hu : α < 2) (hc : 0 < c)
    (C C' P : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ first : ℝ, 0 < first → first ≤ 1 → L b 0 ^ (-P) ≤ first ^ α →
    ∀ (W : ℕ → Schauder.Window) (z : Trials W α b first c C) (B : ℝ) (n : ℕ)
      (y : ℕ → Stage b) {c' S : ℝ}, Growth b c' C' n (lengths y) →
      (∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j) →
      S ∈ Icc 0 (T b) → Plateaus ha hu B S n z y → Nested ha hu B S n z y →
      (∀ i < n, EqOn (y i).M (matrix ha hu.le B (T_pos b) n z i) (Icc 0 S)) →
      Recovered ha hu B S n z y := by
  filter_upwards [eventually_ge_atTop 40,moving_inside_uniform,
    TrialWidths.eventually_realized ha hu hc C C' P] with b hb hbox hr
  intro first hf hf' hp W z B n y c' S hg he hs hpl hn hm i hi t ht p F
  have ht' := Icc_subset_Icc_right hs.2 ht
  have hin : Inside b p i t := hbox p i t ht' (TrialWidths.width_succ_le
    (first := first) hg hi.le ht')
  have htr : Trapped ha hu.le B n z p i t := fun x hx => hn.2 t ht i hi x hx
  obtain ⟨h₁,h₂,h₃⟩ := htr.smooth ht' hin
  refine ⟨h₁,h₂,h₃,htr.eqOn ht',fun V hv => hv S hs ?_ t ht⟩
  intro u hu'
  have hu'' := Icc_subset_Icc_right hs.2 hu'
  exact hr first hf hp W z B n y hg he i hi.le ⟨u,hu''⟩
    (fun j hj => fixed_square hpl hf hf' hb hs.2 hu' (hj.trans hi.le)) (hm i hi hu')

end GsqgSingular.TrialYoung
