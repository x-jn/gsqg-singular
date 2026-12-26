/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.Series

@[expose] public section

/-!
# A one-free-slot bound for the derivative of the potential

A formal multilinear series need not be symmetric. The exact derivative
inserts the increment into each position. A continuous subadditive
functional of the output may be estimated one insertion at a time.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set Filter
open scoped ENNReal
namespace GsqgSingular.FirstGraph

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {a : Y → ℝ} (P : FormalMultilinearSeries ℂ X Y)

omit [NormedSpace ℂ Y] in
theorem subadditive_sum {ι : Type*} (h₀ : a 0 = 0)
    (ha : ∀ x y, a (x+y) ≤ a x + a y)
    (s : Finset ι) (f : ι → Y) :
    a (∑ i ∈ s, f i) ≤ ∑ i ∈ s, a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h₀]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (ha _ _).trans (add_le_add le_rfl ih)

omit [NormedSpace ℂ Y] in
theorem subadditive_hasSum {ι : Type*} (h₀ : a 0 = 0)
    (ha : ∀ x y, a (x+y) ≤ a x + a y) (hc : Continuous a)
    {f : ι → Y} {x : Y} (hf : HasSum f x) {g : ι → ℝ} {B : ℝ}
    (hg : HasSum g B) (h : ∀ i, a (f i) ≤ g i) : a x ≤ B :=
  le_of_tendsto_of_tendsto' ((hc.tendsto _).comp hf) hg (fun s =>
    (subadditive_sum h₀ ha s f).trans (Finset.sum_le_sum fun i _ => h i))

open Fintype ContinuousLinearMap in
theorem deriv_insertions (n : ℕ) (w z : X) :
    P.derivSeries n (fun _ => w) z =
      ∑ s : {s : Finset (Fin (1+n)) // s.card = n},
        P (1+n) (s.val.piecewise (fun _ => w) (fun _ => z)) := by
  simp only [FormalMultilinearSeries.derivSeries,compFormalMultilinearSeries_apply,
    FormalMultilinearSeries.changeOriginSeries,compContinuousMultilinearMap_coe,
    ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.coe_coe,Function.comp_apply,map_sum,
    _root_.sum_apply,continuousMultilinearCurryFin1_apply,Matrix.zero_empty]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fin.snoc_zero,FormalMultilinearSeries.changeOriginSeriesTerm_apply]

omit [NormedAddCommGroup X] [NormedSpace ℂ X] in
theorem one_slot {n : ℕ} (s : Finset (Fin (n+1))) (hs : s.card = n) (w z : X) :
    ∃ i : Fin (n+1), s.piecewise (fun _ => w) (fun _ => z) =
      Function.update (fun _ => w) i z := by
  have h : sᶜ.card = 1 := by rw [Finset.card_compl,Fintype.card_fin,hs]; omega
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
  refine ⟨i,funext fun j => ?_⟩
  have hj : j ∉ s ↔ j = i := by rw [← Finset.mem_compl,hi,Finset.mem_singleton]
  by_cases he : j = i
  · subst j
    simp [hj.mpr rfl]
  · have hm : j ∈ s := by simpa using mt hj.mp he
    rw [Function.update_of_ne he,Finset.piecewise_eq_of_mem _ _ _ hm]

theorem insertion_bound (h₀ : a 0 = 0) (ha : ∀ x y, a (x+y) ≤ a x + a y)
    {w z : X} {n : ℕ} {B : ℝ}
    (h : ∀ i : Fin (n+1), a (P (n+1) (Function.update (fun _ => w) i z)) ≤ B) :
    a (P.derivSeries n (fun _ => w) z) ≤ (n+1 : ℝ) * B := by
  rw [deriv_insertions,Nat.add_comm 1 n]
  refine (subadditive_sum h₀ ha _ _).trans ?_
  have hh (s : {s : Finset (Fin (n+1)) // s.card = n}) :
      a (P (n+1) (s.val.piecewise (fun _ => w) (fun _ => z))) ≤ B := by
    obtain ⟨i,hi⟩ := one_slot s.val s.property w z
    rw [hi]
    exact h i
  refine (Finset.sum_le_sum fun s _ => hh s).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_finset_len,Fintype.card_fin,
    Nat.choose_succ_self_right,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem tangent_bound [CompleteSpace Y] (h₀ : a 0 = 0)
    (ha : ∀ x y, a (x+y) ≤ a x + a y) (hc : Continuous a)
    {w z : X} (h₁ : P 1 = 0) (hr : ‖w‖ₑ < P.radius)
    {B : ℕ → ℝ} {b : ℝ} (hB : HasSum (fun n : ℕ => ((n:ℝ)+2) * B n) b)
    (h : ∀ (n : ℕ) (i : Fin (n+2)),
      a (P (n+2) (Function.update (fun _ => w) i z)) ≤ B n) :
    a (fderiv ℂ P.sum w z) ≤ b := by
  rw [FormalMultilinearSeries.fderiv_sum hr]
  have hh := P.derivSeries.hasSum (x := w) (by
    rw [Metric.mem_eball,edist_zero_right]
    exact hr.trans_le P.radius_le_radius_derivSeries)
  have hs : HasSum (fun n : ℕ => P.derivSeries (n+1) (fun _ => w) z)
      (P.derivSeries.sum w z) := by
    have h₀' := P.derivSeries_eq_zero (n := 0) h₁
    simpa [Finset.sum_range_one,h₀'] using
      (hasSum_nat_add_iff' 1).mpr ((ContinuousLinearMap.apply ℂ Y z).hasSum hh)
  apply subadditive_hasSum h₀ ha hc hs hB
  intro n
  have hi := insertion_bound P h₀ ha (n := n+1) (h n)
  simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using hi

end GsqgSingular.FirstGraph
