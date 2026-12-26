/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentYoungCore
public import GsqgSingular.PreparedYoungTrial
public import GsqgSingular.OldFieldBudget
public import GsqgSingular.CausalObservedBudget

@[expose] public section

/-!
# Young-layer bounds for the physical comparison

The field used away from the plateau is the full smooth preparation,
without the supplementary vertical cutoff used in a graph transform.
Only the real L¹ estimate on the restricted trial scalar is used here.
-/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ContDiff
namespace GsqgSingular.BareTangent

open Scales FrameChain
open TrialUpdate (Trials packetRate packetRate_bounds)
open Causal.Observed (cutoff)
open PV.Convolution (component)
open GlobalEnergy (jet Word)
open PreparedYoung (velocity strength strength_pos narrow)

variable {α b c C first d q : ℝ} {W : ℕ → Schauder.Window} {f : Field}

def prepared (ha : 1 < α) (hu : α < 2) (B : ℝ) (n : ℕ)
    (z : Trials W α b first c C) (p : Stage b) (i : ℕ) : Velocity :=
  fun t => velocity α (cutoff α b i) (TrialYoung.movingData ha hu.le B n i z p t)

def jetStrength (ha : 1 < α) := ∑ k ∈ Finset.range 7, strength ha k

theorem prepared_component (ha : 1 < α) (hd : 1 ≤ d) (h : Integrable f)
    (hA : PreparedYoung.size f ≤ q^2) (hq : jetStrength ha ≤ q)
    (j : Bool) (u : Word) (hu : u.length ≤ 6) (x : Point) :
    |jet 1 u (fun y => component j (velocity α d f y)) x| ≤ q^3 := by
  have h₁ := plane_jet_norm (PreparedYoung.speed_smooth ha hd h j) u x
  have h₂ := (PreparedYoung.speed_bound ha hd h j u.length).uniform x
  have hs : strength ha u.length ≤ jetStrength ha :=
    Finset.single_le_sum (f := strength ha) (fun k _ => (strength_pos ha k).le)
      (Finset.mem_range.mpr (show u.length < 7 by omega))
  have hq' := hs.trans hq
  exact (h₁.trans h₂).trans ((mul_le_mul hq' hA (PreparedYoung.size_nonneg f)
    ((strength_pos ha _).le.trans hq')).trans_eq (by ring))

theorem young_bound (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (hC : 1 ≤ C) :
    ∀ᶠ b : ℝ in atTop, ∀ {first : ℝ}, 0 < first →
      ∀ {W : ℕ → Schauder.Window} (B : ℝ) (n i : ℕ)
        (p : Trials W α b first c C → Stage b), Family p →
      ∀ τ : ℝ, (∀ z, (p z).admissible c C τ i) →
      ∀ (z : Trials W α b first c C) (t : ℝ), t ∈ Icc 0 (T b) →
        let a := TrialYoung.movingData ha hu.le B n i z (p z) t
        let Y := prepared ha hu B n z (p z) i t
        let q := Q b (i+1)
        let d := cutoff α b i
        Integrable a ∧ narrow a ∧ q ≤ d ∧ TrialYoung.radius b (i+1) ≤ 1 ∧
        ContDiff ℝ ∞ Y ∧ ∀ j : Bool, ∀ u : Word, u.length ≤ 6 →
          ∀ x, |jet 1 u (fun y => component j (Y y)) x| ≤ q^3 := by
  filter_upwards [PreparedYoung.trial_source ha hu hc hC one_pos 0 0 6,
    OldField.eventually_Q (jetStrength ha), eventually_ge_atTop (1:ℝ)] with b hp hq hb
  intro first hf W B n i p hpf τ had z t ht a Y q d
  obtain ⟨hr,hs⟩ := hp first hf W B n i p hpf τ had
  have hi : Integrable a := hs.1.1 z t ht
  obtain ⟨_,hn,_,hm⟩ := hs.2 z t ht
  have hq₀ : 1 ≤ q := one_le_Q b (i+1)
  have hqd : q ≤ d := by
    have hd : q^2 ≤ d := by
      have h := hr.2.2.1
      rw [PacketBudget.q_scales] at h
      exact h
    exact (le_self_pow₀ hq₀ (by decide : (2:ℕ) ≠ 0)).trans hd
  have hr₁ : TrialYoung.radius b (i+1) ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (one_lt_L (zero_lt_one.trans_le hb) _).le)
  have hm' : PreparedYoung.size a ≤ q^2 := by
    rw [PreparedYoung.sourceMass,PacketBudget.q_scales,PacketBudget.next_scales] at hm
    have h₁ := (packetRate_bounds (zero_lt_one.trans ha) hc).1
    have h₂ := L_pos b (i+1)
    exact hm.trans (mul_le_of_le_one_right (sq_nonneg _)
      (exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))))
  exact ⟨hi,hn,hqd,hr₁,PreparedYoung.velocity_smooth ha (hq₀.trans hqd) hi,
    prepared_component ha (hq₀.trans hqd) hi hm' (hq (i+1))⟩

end GsqgSingular.BareTangent
