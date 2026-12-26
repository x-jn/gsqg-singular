/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateTrial
public import GsqgSingular.Horizontal.LatticeReal

@[expose] public section

/-!
# The compact graph in physical coordinates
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
open PreparedYoung (packetGrid)
open PacketBudget (radius cap)
open scoped ComplexConjugate Real

namespace Late

variable {Y X : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {G : Grid} {K : ℝ≥0∞} {W : Weights Y} {m : ℕ} {ε α C H l D T : ℝ}
    {a : X → Path} {τ : X → Y → Icc 0 T} {L U : X → Y → ℝ}

theorem hermitian_iff (u : Space G K W (domain ε) m) :
    Hermitian u ↔ ∀ t y j, atom u t y (-j) = conj (atom u t y j) := by
  simp only [Hermitian,atom_value]
  exact ⟨fun h t y j => h j t y,fun h j t y => h t y j⟩

theorem eval_field {u : Space G K W (domain ε) m} (h : Hermitian u)
    (x : ℝ) (t : Y) (y : domain ε) :
    eval G K W m x t y u = (field u t (x,y):ℂ) := by
  have he := h.represents t (x,y.val) y.property
  rw [value,Compactness.rep_of_mem _ y.property,component_eq _ _ (Nat.zero_le m)] at he
  exact he

namespace Estimates

variable {g : X → Graph W ε C H l m → Graph W ε C H l m}
    (h : Estimates W ε α C H l D m a τ L U g) (z : X)
    {u : Graph W ε C H l m} (hu : ‖u‖ ≤ 1/32) (hr : Hermitian u)

include h hu hr
theorem real : Hermitian (g z u) :=
  (hermitian_iff _).mpr fun t y =>
    (h.2.2.2.2.2 z u hu t y ((hermitian_iff _).mp hr t y)).1


theorem observe_physical (t : Y) (x : ℝ) (y : domain ε)
    (hx : |x| ≤ π*(packetGrid H l).N) :
    observe (packetGrid H l) (ENNReal.ofReal (cap C l)) W m t x y (g z u) =
      ((U z t * PreparedYoung.potential α (radius α 20 l) (a z (τ z t))
        (x/L z t,y.val+field u t (x,y)):ℝ):ℂ) := by
  have he := (h.2.2.2.2.2 z u hu t y ((hermitian_iff _).mp hr t y)).2 x hx
  dsimp only at he
  rw [eval_field hr,Complex.ofReal_re] at he
  exact he

theorem field_physical (t : Y) (x : ℝ) (y : domain ε)
    (hx : |x| ≤ π*(packetGrid H l).N) :
    field (g z u) t (x,y) = U z t * PreparedYoung.potential α (radius α 20 l)
      (a z (τ z t)) (x/L z t,y.val+field u t (x,y)) := by
  apply Complex.ofReal_injective
  rw [← eval_field (h.real z hu hr)]
  exact h.observe_physical z hu hr t x y hx

end Estimates
end Late
end GsqgSingular.YoungStrip

