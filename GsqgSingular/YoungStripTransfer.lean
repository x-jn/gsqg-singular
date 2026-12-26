/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripInversion
public import GsqgSingular.Horizontal.LatticeEquiv
public import GsqgSingular.GraphLevelResponseSymmetry

@[expose] public section

/-!
# From the lattice isometry to the first-strip graph variables
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped
open Horizontal.KernelData (Strip)
open GraphLevel.ErrorMode.Time (J column OddAt)
open scoped ComplexConjugate

variable {S ε : ℝ} {m : ℕ} {G : Grid} {W : Weights (J S)}

abbrev iso (G : Grid) (W : Weights (J S)) (ε : ℝ) (m : ℕ) :
    Space G ∞ W (domain ε) m ≃ₗᵢ[ℂ] Strip W G.measure ε m :=
  firstIso G W (domain ε) m

variable (u : Space G ∞ W (domain ε) m)

theorem coeff_iso (j : ℤ) :
    Weights.coeff (iso G W ε m u) (G.freq j) = coeff u j :=
  firstIso_coeff u j

theorem synth_iso (x : ℝ) (t : J S) :
    StarProduct.synth G.measure (Weights.coeff (iso G W ε m u)) x t =
      synth G ∞ W (domain ε) m x t u :=
  synth_firstIso u x t

theorem column_iso (h : 0 ≤ S) (x : ℝ) (t : J S) (y : domain ε) :
    column h (iso G W ε m u) 0 ((t,x),y) = (eval G ∞ W m x t y u).re := by
  rw [GraphLevel.ErrorMode.Time.column_eq,synth_iso]
  rfl

theorem eval_iso (h : 0 ≤ S) (hu : KernelData.Hermitian (iso G W ε m u))
    (x : ℝ) (t : J S) (y : domain ε) :
    eval G ∞ W m x t y u = (column h (iso G W ε m u) 0 ((t,x),y) : ℂ) := by
  have hr := GraphLevel.ErrorMode.Time.column_represents h hu t (x,y.val) y.property
  simp only [Weights.synth_atTime,synth_iso,value,Compactness.rep_of_mem _ y.property,
    component_eq _ _ (Nat.zero_le m),GraphLevel.slice] at hr
  exact hr

theorem hermitian_iso (h : ∀ t y x, conj (eval G ∞ W m x t y u) = eval G ∞ W m x t y u) :
    KernelData.Hermitian (iso G W ε m u) := by
  apply Capped.ae_iff.mpr
  intro j t y
  rw [← G.freq_neg,coeff_iso,coeff_iso,← atom_value,← atom_value]
  exact atom_conj _ _ _ (h t y) j

theorem odd_iso (t : J S) (h : OddAt (iso G W ε m u) t) (y : domain ε) (j : ℤ) :
    atom u t (flip y) (-j) = -atom u t y j := by
  have hh := Capped.ae_iff.mp h j y y.property
  rw [← G.freq_neg,coeff_iso,coeff_iso] at hh
  rw [atom_value,atom_value]
  exact hh

def EvenAt (v : Strip W G.measure ε m) (t : J S) : Prop :=
  ∀ᵐ k ∂G.measure, ∀ y ∈ domain ε,
    value 0 (Weights.coeff v (-k) t) (-y) = value 0 (Weights.coeff v k t) y

theorem even_iso (t : J S)
    (h : ∀ y x, eval G ∞ W m (-x) t (flip y) u = eval G ∞ W m x t y u) :
    EvenAt (G := G) (iso G W ε m u) t := by
  apply Capped.ae_iff.mpr
  intro j y hy
  rw [← G.freq_neg,coeff_iso,coeff_iso]
  have he := atom_even u t ⟨y,hy⟩ (h _) j
  rw [atom_value,atom_value] at he
  exact he

end GsqgSingular.YoungStrip
