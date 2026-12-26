/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffPrefixes
public import GsqgSingular.OffKernelLocal
public import GsqgSingular.OffLimitSpec
public import GsqgSingular.CausalObservedCluster

@[expose] public section

/-! # Uniform estimates outside the lattice -/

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

open Causal.Observed.EndMap (Cluster)

def Simultaneous (S : ℝ) (θ : ℕ → Path) (u : ℕ → Velocity) : Prop :=
  ∀ x ∉ range lattice, ∃ r > 0, ∀ m : ℕ, ∃ B : ℝ, ∀ᶠ n in atTop,
    ∀ t ∈ Ico 0 S, ∀ w : List Bool, w.length ≤ m → ∀ y ∈ closedBall x r,
      |differential w (θ n t) y| ≤ B ∧
      |differential w (fun z => (u n t z).1) y| ≤ B ∧
      |differential w (fun z => (u n t z).2) y| ≤ B

theorem PrefixBounds.local_estimates (h : PrefixBounds α S a q θ)
    (ha : 1 < α) (hu : α < 2) (hs : ∀ n, Solves α (f n).val S (θ n) (u n))
    (he : Expansion S a q θ) (hc : Cluster S q) : Simultaneous S θ u := by
  obtain ⟨⟨M,hM,hbound⟩,h⟩ := h
  intro x hx
  obtain ⟨r,hr,i,hc⟩ := hc x hx
  obtain ⟨C,_,hC⟩ := split_local ha hu r hr
  refine ⟨r,hr,fun m => ?_⟩
  obtain ⟨A,ha'⟩ := (h i).1 m
  obtain ⟨⟨B,hb⟩,⟨D,hd⟩⟩ := (h i).2 m
  refine ⟨max A (max B D + C m * M),?_⟩
  filter_upwards [eventually_ge_atTop i] with n hn
  intro t ht w hw y hy
  have ht' := Ico_subset_Icc_self ht
  have hz : ∀ z ∈ closedBall x (2*r), rest a q i θ n t z = 0 :=
    fun z hzr => rest_zero he hn ht' fun k hik hk => hc n k hik.le hk t ht' z hzr
  obtain ⟨h₁,h₂,h₃⟩ := hC m (Lifetime.slice (hs n) ht') (front_periodic he hn ht')
    (split_at a q i θ n t) (EnergyUnique.velocity_slice (hs n) ht').continuous
    ((hs n).velocityPeriodic t ht') ((hs n).law t ht') (hbound i n hn t ht') hz w hw
    (ha' n hn t ht' w hw) (hb n hn t ht' w hw) (hd n hn t ht' w hw) y hy
  exact ⟨h₁.trans (le_max_left _ _),h₂.trans (le_max_right _ _),h₃.trans (le_max_right _ _)⟩

theorem Simultaneous.fields (h : Simultaneous S θ u) :
    LocalBounds S θ ∧ LocalBounds S (fun n t x => (u n t x).1) ∧
      LocalBounds S (fun n t x => (u n t x).2) := by
  refine ⟨?_,?_,?_⟩
  all_goals
    intro x hx
    obtain ⟨r,hr,hx'⟩ := h x hx
    refine ⟨r,hr,fun m => ?_⟩
    obtain ⟨B,hB⟩ := hx' m
    refine ⟨B,?_⟩
    filter_upwards [hB] with n hn
    intro t ht w hw y hy
    have hz := hn t ht w hw y hy
    first | exact hz.1 | exact hz.2.1 | exact hz.2.2

end GsqgSingular.OffCenter
