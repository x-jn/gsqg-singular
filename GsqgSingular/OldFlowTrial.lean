/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowChain
public import GsqgSingular.OldFlowInitial
public import GsqgSingular.CausalObservedYounger
public import GsqgSingular.TrialWidthsScale
public import GsqgSingular.TrialInterior

@[expose] public section

/-!
# Strict nesting from the local velocity estimates on a trial

The time-zero part and the closed-prefix implication share one threshold.
The latter only uses non-strict fourth derivative tests. The true velocity
difference is estimated directly, independently of any support improvement.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Scales FrameChain FiniteHistory LayerScale
open SmoothStability (Smooth)
open TrialUpdate (Trials Entry phased agrees rowLengths)
open Causal.Observed (younger_speed first_width)
set_option maxRecDepth 4096

variable {α b first B S c C τ c₀ K D : ℝ} {hα : 1 < α} {hu : α < 2}
    {n i : ℕ} {W : ℕ → Schauder.Window} {z : Trials W α b first c C}
    {y : ℕ → Stage b} {d : WaveBounds}

theorem eventually_interior :
    ∀ᶠ b : ℝ in atTop, ∀ {c C : ℝ} {n : ℕ} {y : ℕ → Stage b},
      LayerScale.Growth b c C n (lengths y) → ∀ i, i+1 < n → ∀ t ∈ Icc 0 (T b),
        TrialYoung.Inside b (y i) i t := by
  filter_upwards [TrialYoung.moving_inside_uniform] with b hb
  intro c C n y hg i hi t ht
  exact hb _ i t ht (TrialWidths.width_succ_le (first := 1) hg
    (i := i) (Nat.le_of_lt (Nat.lt_of_succ_lt hi)) ht)

set_option maxHeartbeats 500000 in
theorem trial_support (ha : 1 < α) (hu : α < 2) (hD : 0 ≤ D)
    (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (h₀ : 0 < c₀) (h₀' : c₀ ≤ 1)
    (hk : 8 ≤ K) (hk' : 1 ≤ K*d.lo) (hcK : C ≤ K) (P : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {W : ℕ → Schauder.Window} {first : ℝ} {n : ℕ}
      (B : ℝ) (z : Trials W α b first c C)
      {s : Trials W α b first c C → Wave → Smooth → Prop}
      {r : ℕ → Trials W α b first c C → Stage b → Wave → Smooth → Prop}
      (o : ℕ → Entry (Trials W α b first c C) b),
      0 < first → first ≤ 1 → L b 0 ^ (-P) ≤ first^α →
      laws d α b c C τ c₀ → phased W s r d α c C τ c₀ n o → agrees n o z → Starts n z →
      let y := fun i => (o i).y z
      let f := fun i => ((o i).wave z).f
      Tight ha hu B 0 n z y ∧
      ∀ S ≤ T b, physical ha hu n B z S →
        ∀ (m : ℝ) (V : ℕ → Path), RecoveryEnergy.Bounds ha hu B S D m n z y V →
        Locals ha hu B S c₀ K n z y f → Tight ha hu B S n z y := by
  have hα := zero_lt_one.trans ha
  have hl := eventually_path_bounds hd hc hC hα hu hτ hτ' h₀ h₀' (hC.trans hcK) hk' P
  have hv := younger_speed ha hu hD (budget d c₀ C) P
  have ht := eventually_tail_scales hα.le D

  filter_upwards [hl,hv,ht,eventually_interior,eventually_gt_atTop 0] with b hl hv ht hi hb
  intro W first n B z s r o hf hf' hfa hchain ho hz hstart y f
  have hfirst := first_width ha hf hf' hfa
  have hg : LayerScale.Growth b c (budget d c₀ C) n (lengths y) := chain.growth_at hchain ho z
  have hint := hi hg
  refine ⟨hstart.zero hb hf ht (hl.2.1 _ hfirst) (fun i => (hl.2.2 i).2.2)
    (fun i h => hint i h 0 (left_mem_Icc.mpr (T_pos _).le)),?_⟩
  intro S hs hp m V hB hlocal
  have htail : TailSpeed ha hu B S D n z y := by
    intro i hi' t ht' u
    exact (hv B z hfirst hg hs (fun j hj => (hz j hj).2) hB.1 i hi' t ht' u).1
  have hcomp := hl.comparisons hcK hk ⟨hp.2.positive.le,hs⟩ hfirst ho z hlocal
  exact hcomp.tight ht hp hs hf hstart htail
    (fun i h t ht' => hint _ h _ (Icc_subset_Icc_right hs ht'))

end GsqgSingular.OldFlow
end
