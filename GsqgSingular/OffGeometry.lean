/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffGeometrySpec
public import GsqgSingular.RecoveryEnergyNesting
public import GsqgSingular.LayerBounds

@[expose] public section

/-!
# Uniform separation on every fixed prefix

Only finitely many earlier widths need lower bounds. Each strip is
constant on the protected open region containing every later support.
The resulting distance estimate applies also across period seams.
-/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace GsqgSingular.OffCenter

open Scales LayerScale FrameChain FiniteHistory RecoveryEnergy
open TrialUpdate (Trials)

variable {α b first c C c' C' : ℝ} {W : ℕ → Schauder.Window}
  {ha : 1 < α} {hu : α < 2} {B : ℕ → ℝ}
  {x : ℕ → Trials W α b first c C} {Y : ℕ → ℕ → Stage b}

theorem width_floor {g : Rows} (hf : 0 < first)
    (hg : ∀ n, Growth b c' C' n (g n)) (i : ℕ) :
    ∃ d > 0, ∀ n, i ≤ n → ∀ t ∈ Icc 0 (T b), d ≤ width b first (g n) i t := by
  cases i with
  | zero => exact ⟨first,hf,fun _ _ _ _ => le_rfl⟩
  | succ i =>
    refine ⟨w b i / (2 * Real.exp (C' * L b i)),
      div_pos (w_pos _ _) (mul_pos zero_lt_two (Real.exp_pos _)),?_⟩
    intro n hi t ht
    have hi' : i ≤ n := Nat.le_of_succ_le hi
    exact div_le_div_of_nonneg_left (w_pos _ _).le ((hg n).pos hi' ht) ((hg n).upper hi' ht)

/-- The lower bound may depend on both the prefix length and the initial
width. It is independent of the last index in the row and of time. -/
theorem prefix_width (hf : 0 < first) (hg : ∀ n, Growth b c' C' n (lengths (Y n)))
    (i : ℕ) :
    ∃ r > 0, r ≤ (1/100:ℝ) ∧ ∀ n : ℕ, i ≤ n → ∀ t ∈ Icc 0 (T b),
      ∀ j ≤ i, 32*r < span (Y n) first t j := by
  induction i with
  | zero =>
    refine ⟨min (1/100) (first/64),lt_min (by norm_num) (by positivity),min_le_left _ _,?_⟩
    intro n _ t _ j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    change 32 * _ < first
    linarith only [hf,min_le_right ((1:ℝ)/100) (first/64)]
  | succ i ih =>
    obtain ⟨r,hr,hr',h⟩ := ih
    obtain ⟨d,hd,hlower⟩ := width_floor (g := fun n => lengths (Y n)) hf hg (i+1)
    refine ⟨min r (d/64),lt_min hr (by positivity),(min_le_left _ _).trans hr',?_⟩
    intro n hi t ht j hj
    rcases lt_or_eq_of_le hj with hl|rfl
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 32)).trans_lt
        (h n (by omega) t ht j (by omega))
    have hl : d ≤ span (Y n) first t (i+1) := hlower n hi t ht
    linarith only [min_le_right r (d/64),hd,hl]

/-- On the full lift, all later strips vanish on a closed neighbourhood of
each point where any one of the retained gradients is nonzero. -/
theorem nested_separation
    (hf : 0 < first) (hf' : first ≤ 1) (hb : 40 ≤ b)
    (hr : ∀ i, Q b (i+1) + 1/4 ≤ GlobalEnergy.testRadius α b i)
    (hg : ∀ n, Growth b c' C' n (lengths (Y n)))
    (hn : ∀ n, Nested ha hu (B n) (T b) n (x n) (Y n))
    (hp : ∀ n, Plateaus ha hu (B n) (T b) n (x n) (Y n)) :
    Separation (T b) (fun n => strip ha hu.le (B n) (T_pos b) n (x n)) := by
  intro i
  obtain ⟨r,hr₀,hr₁,hw⟩ := prefix_width hf hg i
  refine ⟨r,hr₀,hr₁,?_⟩
  intro n hi t ht z j hj hz y hy k hk hk'
  have h := (hn n).protected (hp n) hf hf' hb le_rfl hr t ht j (hj.trans hi)
  have hnot : z ∉ region α first (Y n) t j := by
    intro hmem
    have he : strip ha hu.le (B n) (T_pos b) n (x n) j t =ᶠ[𝓝 z] (fun _ => (1:ℝ)) := by
      filter_upwards [h.1.mem_nhds hmem] with w hw
      exact h.2.1 hw
    exact hz (by rw [he.fderiv_eq]; simp)
  by_contra hne
  have hs : y ∈ tsupport (strip ha hu.le (B n) (T_pos b) n (x n) k t) :=
    subset_closure (show y ∈ Function.support
      (strip ha hu.le (B n) (T_pos b) n (x n) k t) from hne)
  have hsep := h.2.2 z hnot y
    (support_subset_younger ha hu.le (B n) hf (x n) (hj.trans_lt hk) hk' ht hs)
  have hy' : ‖y-z‖ ≤ 4*r := by simpa only [dist_eq_norm] using mem_closedBall.mp hy
  linarith only [hsep,hw n hi t ht j hj,hy',PV.Convolution.radius_le_twice (y-z)]

end GsqgSingular.OffCenter
