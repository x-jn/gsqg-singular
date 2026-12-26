/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierRegular
public import GsqgSingular.BandSmoothDefs

@[expose] public section

/-!
# Norms of the simultaneous representatives
-/

noncomputable section
namespace GsqgSingular.Carrier
open Horizontal Horizontal.VerticalJet Finset
open scoped ComplexConjugate

variable {ε C : ℝ} {m : ℕ} {f g : ℝ → ℂ}

theorem jet_conj_norm (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (u v : Jet (domain ε) m) (he : value 0 v = fun y => conj (value 0 u y)) : ‖v‖ = ‖u‖ := by
  obtain ⟨hE,hd⟩ := domain_geometry h₀ hε
  have hc (n : ℕ) (hn : n ≤ m) : value n v = fun y => conj (value n u y) := by
    induction n with
    | zero => exact he
    | succ n ih =>
      funext y
      by_cases hy : y ∈ domain ε
      · have hu : HasDerivWithinAt (value n u) (value (n+1) u y) (domain ε) y :=
          deriv_component _ _ hE u hn hy
        have hv : HasDerivWithinAt (value n v) (value (n+1) v y) (domain ε) y :=
          deriv_component _ _ hE v hn hy
        rw [ih (by omega)] at hv
        have h : HasDerivWithinAt (fun y => conj (value n u y))
            (conj (value (n+1) u y)) (domain ε) y :=
          Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt _ hu
        exact (hv.derivWithin (hd _ hy)).symm.trans (h.derivWithin (hd _ hy))
      · simp [value, Compactness.rep, hy]
  rw [norm_eq_sum _ _ v,norm_eq_sum _ _ u]
  apply sum_congr rfl
  intro i _
  have hi (y : domain ε) : ‖coord (domain ε) m i v y‖ = ‖coord (domain ε) m i u y‖ := by
    have h := congrFun (hc i.val (Nat.le_of_lt_succ i.isLt)) y
    simp only [value,component_val,Compactness.rep_of_mem _ y.property] at h
    rw [h,Complex.norm_conj]
  exact le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y =>
    (hi y).trans_le (ContinuousMap.norm_coe_le_norm _ _))
    ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y =>
    (hi y).symm.trans_le (ContinuousMap.norm_coe_le_norm _ _))

variable (h₀ : 0 < ε) (hε : ε ≤ 1/10)

include h₀ hε

theorem size_zero (m : ℕ) : size ε m 0 = 0 := by
  simpa only [value_zero,norm_zero] using size_value h₀ hε (0 : Jet (domain ε) m)

theorem size_mono (hf : Regular ε f) {l : ℕ} (hle : l ≤ m) : size ε l f ≤ size ε m f := by
  obtain ⟨u,rfl⟩ := hf m
  obtain ⟨v,hv,h⟩ := lower_rep hle u
  rw [size_value h₀ hε u,←hv,size_value h₀ hε v]
  exact h

theorem size_smul (hf : Regular ε f) (m : ℕ) (c : ℂ) :
    size ε m (c • f) = ‖c‖ * size ε m f := by
  obtain ⟨u,rfl⟩ := hf m
  rw [←value_smul,size_value h₀ hε,size_value h₀ hε,norm_smul]

theorem size_neg (hf : Regular ε f) (m : ℕ) : size ε m (-f) = size ε m f := by
  simpa using size_smul h₀ hε hf m (-1)

theorem size_conj (hf : Regular ε f) (m : ℕ) :
    size ε m (fun y => conj (f y)) = size ε m f := by
  obtain ⟨u,hu⟩ := hf m
  obtain ⟨v,hv⟩ := hf.conjugate h₀ hε m
  rw [←hv,←hu,size_value h₀ hε v,size_value h₀ hε u]
  exact jet_conj_norm h₀ hε u v (by rw [hu,hv])

theorem size_add (hf : Regular ε f) (hg : Regular ε g) (m : ℕ) :
    size ε m (f+g) ≤ size ε m f + size ε m g := by
  obtain ⟨u,rfl⟩ := hf m
  obtain ⟨v,rfl⟩ := hg m
  rw [←value_add,size_value h₀ hε,size_value h₀ hε,size_value h₀ hε]
  exact norm_add_le _ _

theorem size_sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, Regular ε (F i)) (m : ℕ) :
    size ε m (∑ i ∈ s, F i) ≤ ∑ i ∈ s, size ε m (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [size_zero h₀ hε]
  | @insert i s hi ih =>
    have h' : ∀ j ∈ s, Regular ε (F j) := fun j hj => h j (mem_insert_of_mem hj)
    rw [sum_insert hi,sum_insert hi]
    exact (size_add h₀ hε (h _ (mem_insert_self _ _)) (Regular.sum h') m).trans
      (add_le_add le_rfl (ih h'))

theorem size_le_of_bound (h : Band.JetBound ε f m C) :
    size ε m (cut ε f) ≤ C := by
  obtain ⟨v,hv,he⟩ := h
  rw [←value_eq_cut he,size_value h₀ hε]
  exact hv

theorem bound_of_size (hf : Regular ε f) (m : ℕ) :
    Band.JetBound ε f m (size ε m f) := by
  obtain ⟨v,rfl⟩ := hf m
  exact ⟨v,(size_value h₀ hε v).symm.le,fun _ _ => rfl⟩

end GsqgSingular.Carrier
