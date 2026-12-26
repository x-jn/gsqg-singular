/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffBudget

@[expose] public section

/-! # Uniform initial bounds before choosing the fixed prefix -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.OffCenter

open MeasureTheory Metric SmoothLimit SmoothStability
open Scales LayerScale FrameChain TrialUpdate
open FiniteHistory (datum strip caps physical)
open StripLimit (Expansion InitialJets)
open scoped ContDiff ENNReal Topology
variable {α b first c C c' C' S r t : ℝ} {W : ℕ → Schauder.Window}
  {q : StripLimit.Profile} {g : LayerScale.Rows} {a : StripLimit.Amplitude}
  {θ : ℕ → Path} {u : ℕ → Velocity}
  {f : ℕ → Smooth} {i j k n m : ℕ}

set_option maxHeartbeats 2000000
set_option maxRecDepth 7500

open Schauder (profile)
open FiniteHistory (strip_initial referenceWidth)
variable {z : ℕ → Trials W α b first c C}

theorem Recovered.initial (h : Recovered z q u g) (ha : 1 < α)
    (hb : 0 < b) (hf : 0 < first) (hc : 0 < c') (hC : 0 < C')
    (hg : ∀ n, Growth b c' C' n (g n)) :
    InitialJets (amplitudes α b first g) q := by
  obtain ⟨hα,hu,B,Y,_,hcap,_,_,rfl,_,_⟩ := h
  apply LayerScale.initial hb (zero_lt_one.trans ha) hc hC hf hg
  intro m
  obtain ⟨D',hD',hm⟩ := hcap m
  refine ⟨D',hD',?_⟩
  intro n i hi' t ht v hv x hx
  have h₁ : width b first (g n) i 0 = referenceWidth b first i := by
    cases i with
    | zero => rfl
    | succ j => exact (hg n).initial_width (Nat.le_of_succ_le hi')
  rw [mem_singleton_iff] at ht
  rw [ht, h₁]
  apply le_trans _ (hm i v hv)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg
    (h₁ ▸ ((hg n).width hf hi' (left_mem_Icc.mpr (T_pos _).le)).le) m)
  change |differential v (strip hα hu.le (B n) (T_pos b) n (z n) i 0) x| ≤ _
  rw [strip_initial, ← Real.norm_eq_abs]
  have hj := (jet v (profile (z n) i)).norm_coe_le_norm ⟨x,hx⟩
  rw [jet_eq] at hj
  exact hj.trans (((z n).1 i).property.2.2.2.2 v)

theorem initial_front (he : Expansion S a q θ) (hS : 0 < S)
    (h : InitialJets a q) (i : ℕ) : ∀ m, JetBound (Ici i) {0} (front a q i) m := by
  intro m
  obtain ⟨A,hA,h⟩ := h m
  refine ⟨∑' j, |A j|,?_⟩
  intro n hn t ht v hv x hx
  have ht' : t ∈ Icc 0 S := (singleton_subset_iff.mpr (left_mem_Icc.mpr hS.le)) ht
  rw [front_diff he (mem_Ici.mp hn) ht' v,← Real.norm_eq_abs]
  apply StripLimit.norm_sum_le_series _ hA
  intro j hj
  rw [Real.norm_eq_abs,abs_mul]
  exact h n j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans (mem_Ici.mp hn)) t ht v hv x hx

end GsqgSingular.OffCenter
