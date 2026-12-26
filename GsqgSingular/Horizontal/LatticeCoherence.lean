/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeSelect

@[expose] public section

/-!
# Changing the cap commutes with the full convolution and its power series

A smaller cap is implemented by a contraction which keeps every input
coefficient. The estimate for a finite set of output modes therefore
refers to the same sum as the uncapped formula, even for tuples with
arbitrarily large cancelling frequencies.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 750000
open Set
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {ι : Type*} [Fintype ι] {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {J K : ℝ≥0∞} {W : Weights T} {U : ι → Weights T}
    {E : Set ℝ} [CompactSpace E] {m : ℕ} {b a r : ℝ}

def lower (hK : K ≤ J) : Space G J W E m →L[ℂ] Space G K W E m :=
  (restrict G hK (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)).map E m

@[simp] theorem lower_coeff (hK : K ≤ J) (u : Space G J W E m) (j : ℤ) :
    coeff (lower hK u) j = coeff u j := by
  rw [lower, Mask.coefficient]
  exact one_smul ℂ _

theorem lower_contract (hK : K ≤ J) (u : Space G J W E m) :
    ‖lower hK u‖ ≤ ‖u‖ :=
  ((restrict G hK (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)).sum_bound
    u).trans_eq (one_mul _)

theorem lower_injective (hK : K ≤ J) : Function.Injective (lower
    (G := G) (W := W) (E := E) (m := m) hK) := by
  intro u v huv
  refine Capped.ext fun j => ?_
  rw [← lower_coeff hK u, huv, lower_coeff]

theorem norm_le_of_caps (u : Space G ∞ W E m)
    (h : ∀ R : ℝ, 0 < R → ‖lower (show ENNReal.ofReal R ≤ ∞ from le_top) u‖ ≤ b) :
    ‖u‖ ≤ b := by
  have hc : ∀ R : ℝ, 0 < R → ∃ z : Space G (ENNReal.ofReal R) W E m,
      coeff z = coeff u ∧ ‖z‖ ≤ b :=
    fun R hR => ⟨lower le_top u,funext (lower_coeff _ _),h R hR⟩
  obtain ⟨v,hv,hb⟩ := uncap hc
  exact (congrArg norm (Capped.ext (congrFun hv)).symm).trans_le hb

theorem lower_project (hK : K ≤ J) (s : Set ℤ) (u : Space G J W E m) :
    lower hK ((project G J W s).map E m u) =
    (project G K W s).map E m (lower hK u) := by
  refine Capped.ext fun j => ?_
  rw [lower_coeff, project_coeff, project_coeff, funext (lower_coeff hK u)]

theorem lower_select {s : Set ℤ} (hs : ∀ j ∈ s, height K (G.freq j) = |G.freq j|)
    (u : Space G ∞ W E m) :
    (select G K W s hs).map E m (lower le_top u) = (project G ∞ W s).map E m u := by
  refine Capped.ext fun j => ?_
  rw [select_coeff, project_coeff, funext (lower_coeff (show K ≤ ∞ from le_top) u)]

theorem Family.lower_operator (F : Family G U W E m) (hK : K ≤ J)
    (u : ∀ i, Space G J (U i) E m) :
    lower hK (F.operator J u) = F.operator K (fun i => lower hK (u i)) := by
  refine Capped.ext fun j => ?_
  rw [lower_coeff]
  have he (k : ι → ℤ) : paths (fun i => lower hK (u i)) k = paths u k :=
    funext fun _ => lower_coeff _ _ _
  have h := F.coefficient (fun i => lower hK (u i)) j
  simp only [he] at h
  exact (F.coefficient u j).unique h

namespace Expansion
variable (F : Expansion G W E m b a)

theorem lower_sum (hK : K ≤ J) {x : Space G J W E m} (hx : a * ‖x‖ < 1) :
    lower hK ((F.series J).sum x) = (F.series K).sum (lower hK x) := by
  have hx' := (mul_le_mul_of_nonneg_left (lower_contract hK x) F.A_nonneg).trans_lt hx
  have h := (lower hK).hasSum (F.hasSum hx)
  simp only [Family.lower_operator] at h
  exact h.unique (F.hasSum hx')

theorem lower_nonlinear (hK : K ≤ J) {x : Space G J W E m} (hx : a * ‖x‖ < 1) :
    lower hK ((F.nonlinear J).sum x) = (F.nonlinear K).sum (lower hK x) := by
  have hx' := (mul_le_mul_of_nonneg_left (lower_contract hK x) F.A_nonneg).trans_lt hx
  have h := F.lower_sum hK hx
  rw [F.split hx, F.split hx', map_add, Family.lower_operator] at h
  exact add_left_cancel h

/-- The selected outputs of the uncapped power series obey the Lipschitz
bound in the capped norm of the difference. -/
theorem selected_lipschitz {s : Set ℤ}
    (hs : ∀ j ∈ s, height K (G.freq j) = |G.freq j|) (hr : a*r < 1)
    {x y : Space G ∞ W E m} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖(project G ∞ W s).map E m ((F.series ∞).sum x - (F.series ∞).sum y)‖ ≤
      Series.majorant (m+1) (b * 2^m * a) a r *
        ‖lower (show K ≤ ∞ from le_top) (x-y)‖ := by
  have hax := (mul_le_mul_of_nonneg_left hx F.A_nonneg).trans_lt hr
  have hay := (mul_le_mul_of_nonneg_left hy F.A_nonneg).trans_lt hr
  have hsub (u v : Space G ∞ W E m) :
      lower (show K ≤ ∞ from le_top) (u-v) =
      lower (show K ≤ ∞ from le_top) u - lower (show K ≤ ∞ from le_top) v := map_sub _ _ _
  rw [← lower_select hs, hsub, F.lower_sum _ hax, F.lower_sum _ hay, hsub]
  exact (select_contract hs _).trans (F.lipschitz hr
    ((lower_contract _ _).trans hx) ((lower_contract _ _).trans hy))

end Expansion
end GsqgSingular.Horizontal.Capped
