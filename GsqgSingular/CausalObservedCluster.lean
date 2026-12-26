/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RecoveryEnergyNesting
public import GsqgSingular.TrialWidths
public import GsqgSingular.StripLimitMain

@[expose] public section

/-!
# Excluding every sufficiently young strip near a noncentral point

The comparison is made after projection to the angular torus.
The chosen point may lie on a seam of any particular period cell.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Real
namespace GsqgSingular.Causal.Observed.EndMap

open Scales FrameChain FiniteHistory TrialUpdate RecoveryEnergy
open LayerScale (Growth)
open GsqgSingular.Quotient (project_quotient project_zero_iff exists_cell project_lattice)

variable {α b B c C first c' C' t : ℝ} {i n : ℕ}
  {W : ℕ → Schauder.Window} {x : Trials W α b first c C}
  {ha : 1 < α} {hu : α < 2} {y : ℕ → Stage b}

def Cluster (S : ℝ) (q : StripLimit.Profile) : Prop :=
  ∀ x ∉ range lattice, ∃ r > 0, ∃ k : ℕ, ∀ n i, k ≤ i → i ≤ n →
    ∀ t ∈ Icc 0 S, ∀ z ∈ closedBall x (2*r), q n i t z = 0

theorem small_cell (x : Point) (hx : x ∉ range lattice) :
    ∃ r > 0, ∃ η > 0, ∀ z ∈ closedBall x (2*r), ∀ u : Point, ‖u‖ ≤ η →
      Quotient.project z ≠ Quotient.project u := by
  have hn : Quotient.project x ≠ Quotient.project 0 := by
    rw [map_zero,ne_eq,project_zero_iff]
    exact hx
  obtain ⟨U,V,hU,hV,hx',h₀,hdis⟩ := t2_separation hn
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hU.preimage project_quotient.continuous).mem_nhds hx')
  obtain ⟨η,hη,hη'⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hV.preimage project_quotient.continuous).mem_nhds h₀)
  refine ⟨r/2,half_pos hr,η,hη,?_⟩
  intro z hz u hu he
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at hz
  have hz' : Quotient.project z ∈ U := hr' hz
  rw [he] at hz'
  exact disjoint_left.mp hdis hz' (hη' (mem_closedBall_zero_iff.mpr hu))

theorem support_cell (hf : 0 < first) (hb : 40 ≤ b)
    (hg : Growth b c' C' n (lengths y))
    (h : Nested ha hu B (T b) n x y) (hi : i+2 ≤ n)
    (ht : t ∈ Icc 0 (T b)) (u : Point) (hz : u ∈ cell)
    (hne : strip ha hu.le B (T_pos b) n x (i+2) t u ≠ 0) :
    ‖u‖ ≤ 4 * (Q b (i+1) * w b i) := by
  have hj : i+1 < n := hi
  have hy : TrialYoung.younger ha hu.le B n x (i+1) t u ≠ 0 := by
    have h₀ := (TrialYoung.younger_range ha hu.le hf B n x (i+2) ⟨t,ht⟩ u).1
    have hq := lt_of_le_of_ne (TrialYoung.strip_range ha hu.le B n x (i+2) ⟨t,ht⟩ u).1 hne.symm
    have hp : 0 < Schauder.amplitude x (i+2) :=
      (LayerScale.lower_pos hf).trans_le (x.2 (i+2)).property.1
    rw [TrialYoung.younger_succ ha hu.le B n x t hj,Pi.add_apply]
    exact (add_pos_of_pos_of_nonneg (mul_pos hp hq) h₀).ne'
  let e := axis y (i+1) t
  let δ := span y first t (i+1)
  have he : MovingFrame.dot e e = 1 := axis_unit y _ ht
  have hd : 0 < δ := hg.width hf hj.le ht
  have hδ : δ ≤ 2*w b i := TrialWidths.width_succ_le hg (by omega) ht
  obtain ⟨h₁,h₂⟩ := h.2 t ht i hj.le u hz hy
  have hcoord : ‖coord e δ u‖ ≤ Q b (i+1) := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le h₁ (h₂.trans ((vertical_margin hb _).trans
      ((by norm_num : (1/4:ℝ) ≤ 1).trans (one_le_Q _ _))))
  have hr := (PV.Convolution.radius_le_twice (coord e δ u)).trans
    (mul_le_mul_of_nonneg_left hcoord zero_le_two)
  change PV.radius (δ⁻¹ • MovingFrame.transpose e u) ≤ _ at hr
  rw [PV.Convolution.radius_smul,abs_of_pos (inv_pos.mpr hd),transpose_radius he,
    inv_mul_le_iff₀ hd] at hr
  exact ((PV.norm_le_radius _).trans hr).trans ((mul_le_mul_of_nonneg_right hδ
    (mul_nonneg zero_le_two (Q_pos b (i+1)).le)).trans_eq (by ring))

/-- Bounds on the two-dimensional periodic lifts of the active strips.
The radius estimate requires two completed generations. -/
def Sparse (b : ℝ) (q : StripLimit.Profile) : Prop :=
  Cluster (T b) q ∧
  (∀ n i, i ≤ n → ∀ t ∈ Icc 0 (T b), ∀ z, |q n i t z| ≤ 1) ∧
  ∀ n i, i+2 ≤ n → ∀ t ∈ Icc 0 (T b), ∀ z ∈ cell, q n (i+2) t z ≠ 0 →
    ‖z‖ ≤ 4 * (Q b (i+1) * w b i)

theorem nested_cluster (hf : 0 < first) (hb : 40 ≤ b) {B : ℕ → ℝ}
    {x : ℕ → Trials W α b first c C} {Y : ℕ → ℕ → Stage b}
    (hg : ∀ n, Growth b c' C' n (lengths (Y n)))
    (h : ∀ n, Nested ha hu (B n) (T b) n (x n) (Y n)) :
    Sparse b (fun n => strip ha hu.le (B n) (T_pos b) n (x n)) := by
  refine ⟨?_,fun n i _ t ht => StripLimit.strip_height ha hu _ _ _ _ i ht,
    fun n _ hi _ ht => support_cell hf hb (hg n) (h n) hi ht⟩
  intro z hz
  obtain ⟨r,hr,η,hη,hsep⟩ := small_cell z hz
  have hs := (summable_holder (show 0 < b by linarith) zero_lt_one 1).tendsto_atTop_zero
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hs.eventually (gt_mem_nhds (show 0 < η/4 by positivity)))
  refine ⟨r,hr,k+2,?_⟩
  intro n j hj hj' t ht p hp
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, j = i+2 := ⟨j-2,by omega⟩
  obtain ⟨u,hu',l,hp'⟩ := exists_cell p
  change strip ha hu.le (B n) (T_pos b) n (x n) (i+2) t p = 0
  rw [hp',(strip_regular ha hu.le (B n) (T_pos b) n (x n) (i+2) ht).2]
  by_contra hn
  have hs' := hk i (by omega)
  change Q b (i+1) ^ (1:ℝ) * H b (i+1) * w b i ^ (1:ℝ) < η/4 at hs'
  rw [Real.rpow_one,Real.rpow_one] at hs'
  have hc := support_cell hf hb (hg n) (h n) hj' ht u hu' hn
  have hq := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (Q_pos b (i+1)).le (one_le_H b (i+1))) (w_pos b i).le
  exact hsep p hp u (by linarith only [hc,hq,hs']) (by rw [hp',map_add,project_lattice,add_zero])

end GsqgSingular.Causal.Observed.EndMap
