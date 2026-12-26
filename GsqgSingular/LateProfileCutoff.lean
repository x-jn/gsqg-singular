/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileWindow
public import GsqgSingular.LateProfileMargins
public import GsqgSingular.LateGraphCutoff

@[expose] public section

/-!
# Uniform ordinary spatial norms of the actual moving cutoffs
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.LateProfile.Window
open GraphLevel GraphLevel.Estimates LateGraph
open Horizontal.Capped (Grid)
open PV.Convolution.Growth (weight weight_pos)

theorem bump_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ x, ‖iteratedDeriv j bump x‖ ≤ C := by
  obtain ⟨_,A,B,hA,hB,h⟩ := bump_gevrey
  let F := fun j : ℕ => A*B^j*weight j
  have hp (j : ℕ) : 0 ≤ F j := mul_nonneg (by positivity) (weight_pos j).le
  refine ⟨∑ j ∈ Finset.range (m+1), F j,Finset.sum_nonneg (fun i _ => hp i),?_⟩
  intro j hj x
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (h j x (mem_univ x)).trans (Finset.single_le_sum
    (fun i _ => hp i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

theorem window_bound (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ M : ℝ, 0 ≤ M →
      ∀ j ≤ m, ∀ x, ‖iteratedDeriv j (LateGraph.window M) x‖ ≤ B := by
  obtain ⟨C,hC,h⟩ := bump_bound m
  refine ⟨1+(C+C),le_add_of_nonneg_right (add_nonneg hC hC),?_⟩
  intro M hM j hj x
  cases j with
  | zero =>
    rw [iteratedDeriv_zero,Real.norm_eq_abs,abs_of_nonneg (window_range hM _).1]
    exact (window_range hM x).2.trans (le_add_of_nonneg_right (add_nonneg hC hC))
  | succ j =>
    rw [derivative_formula M bump_smooth (window_deriv M)]
    have hv := h j (Nat.le_of_succ_le hj)
    exact (norm_sub_le _ _).trans
      ((add_le_add (hv _) (hv _)).trans (le_add_of_nonneg_left zero_le_one))

theorem cutoff_bound (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {G : Grid} {Δ : ℝ} {i : ℕ},
      1 ≤ Δ → Primitive.radius Δ i < G.period/2 →
      ContDiff ℝ ∞ (eta G Δ i) ∧ ∀ j ≤ m, ∀ x, ‖iteratedDeriv j (eta G Δ i) x‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := window_bound m
  refine ⟨B,hB,?_⟩
  intro G Δ i hΔ hr
  have hp : 0 < Δ := zero_lt_one.trans_le hΔ
  have hper : Function.Periodic (eta G Δ i) (2*(G.period/2)) := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact eta_periodic G Δ i
  exact periodic_regular (by unfold Primitive.radius; positivity) hr hper
    (fun _ hx => eta_eq Δ i hx) (fun _ hx => central_zero hp hx.le) (central_smooth _ _)
    (dilate hΔ (window_smooth _) (h _ (by positivity)))

open Real PacketBudget StripTimes

theorem cutoff_data {α C H A e : ℝ} (ha : 1 < α) (hu : α < 2)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hA : 0 < A) (he : 0 < e) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ {G : Grid} {Δ P : ℝ} {N : ℕ},
      Δ = radius α 30 l → N = rounds (mass C l) →
      halfPeriod H l ≤ P → P = G.period/2 →
      (∀ i ≤ N, ∀ x, |x| ≤ P → Primitive.radius Δ i ≤ |x| → eta G Δ i x = 0) ∧
      (∀ i < N, ∀ x, |x| ≤ P → |x| ≤ Primitive.edge Δ i → eta G Δ (i+1) x = 1) ∧
      ∀ i < N, Bounded (domain e) m (q l ^ A) (fun z => eta G Δ (i+1) z.1) := by
  obtain ⟨B,_,h⟩ := cutoff_bound m
  filter_upwards [period_room ha hu hH hC,cell_step ha hu hH hC,
    (tendsto_mass hA).eventually_ge_atTop B] with l hp hΔ hB
  intro G Δ P N hΔ' hN hP hgp
  subst P
  rw [← hN,← hΔ'] at hp
  have hd := hΔ.1
  rw [← hΔ'] at hd
  have hd' := zero_lt_one.trans_le hd
  refine ⟨fun _ _ _ hx hr => eta_zero hd' hx hr,
    fun _ _ _ hx hr => eta_next_one hd' hx hr,?_⟩
  intro i hi

  have hj := (Primitive.radius_mono hd' hi)
  have hr : Primitive.radius Δ N < G.period/2 := by
    unfold Primitive.radius
    exact lt_of_lt_of_le (by linarith only [hp,hd']) hP
  obtain ⟨hs,hj'⟩ := h hd (hj.trans_lt hr)
  exact (horizontal_bound he hs hj').enlarge hB

end GsqgSingular.LateProfile.Window
