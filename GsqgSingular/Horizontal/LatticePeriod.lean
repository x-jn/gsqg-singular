/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeGraph

@[expose] public section

/-!
# Periodic correction in the capped path norm

The signed correction kernel is the periodized kernel minus the full
one. Its inputs and output include zero. The final projection can be
chosen independently of the time weight and the exponential cap.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 750000
open Set
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    {m : ℕ} {ε r : ℝ} {K : ℝ≥0∞}
    (G : Grid) (W : Weights T) {U : ι → Weights T} (D : GraphLevel.ErrorMode.Family ε m)

/-- An operator bound with independently weighted slots. -/
def errorFamily (hω : ∀ t i, W.ω t ≤ (U i).ω t) (hρ : ∀ t i, W.ρ t ≤ (U i).ρ t)
    (hw : ∀ t, (∏ i, (U i).w t) ≤ W.w t) : Family G U W (domain ε) m :=
  lift G W (fun k => D.kernel W (fun i => G.freq (k i)))
    (D.operatorCost * (Fintype.card ι + 1 : ℝ)^m * 8^Fintype.card ι)
    (by have := D.operatorCost_nonneg; positivity) hω hρ hw
    (fun _ => D.kernel_bound W _)

/-- Series of the periodic correction starting at degree one. -/
def correction (hw : ∀ t, W.w t ≤ 1) :
    Expansion G W (domain ε) m D.operatorCost 8 :=
  diagonal G W hw (fun _ k => D.kernel W (fun i => G.freq (k i))) _ _
    D.operatorCost_nonneg (by norm_num) fun n k v t => by
      simpa only [Fintype.card_fin] using D.kernel_bound W (fun i => G.freq (k i)) v t

variable {G W}

/-- Formula (nl:perdiff), also valid for projections other than deletion
of the output zero mode. -/
theorem periodic_difference (hw : ∀ t, W.w t ≤ 1) (s : Set ℤ)
    (hr : 8*r < 1) {x y : Space G K W (domain ε) m} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    let P := (correction G W D hw).series K
    ‖(project G K W s).map (domain ε) m (P.sum x - P.sum y)‖ ≤
      GraphLevel.ErrorMode.Family.lipschitzCost m D.α D.Q r * D.L^(1-D.α) * ‖x-y‖ := by
  refine ((correction G W D hw).project_lipschitz s hr hx hy).trans_eq ?_
  rw [D.operatorCost_formula]
  congr 1
  unfold GraphLevel.ErrorMode.Family.lipschitzCost Series.majorant
  rw [← tsum_mul_right]
  exact tsum_congr fun _ => by ring

end GsqgSingular.Horizontal.Capped
