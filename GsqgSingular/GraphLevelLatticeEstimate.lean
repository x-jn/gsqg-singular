/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticeSlice
public import GsqgSingular.Horizontal.LatticeMean

@[expose] public section

/-!
# The mean-free periodic discrepancy in physical coordinates

The zero mode is removed from the completed difference. Both input
graphs remain unchanged, and the average is taken at the actual height.
-/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open ErrorMode (errorPotential)

variable {a ε : ℝ} {m : ℕ} {G : Grid} {K : ℝ≥0∞} {W : Weights (Window a)}
    {u v : Space G K W (domain ε) m} {p : ℝ → ℝ}

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

theorem discrepancy_bound (ha : a ≤ 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    (D : ErrorMode.Family ε m) (hq : D.q = fun y => (p y : ℂ))
    (hw : ∀ t, W.w t ≤ 1) (hu : ‖u‖ ≤ 1/32) (hv : ‖v‖ ≤ 1/32)
    (hru : Capped.Hermitian u) (hrv : Capped.Hermitian v) (s : Window a) :
    let E := errorPotential D.α D.L D.δ (W.ω s) p
    let f := slice (graph ha u) s
    let g := slice (graph ha v) s
    Estimates.Bounded (Estimates.domain ε) m
      (2^m * W.w s * (ErrorMode.Family.lipschitzCost m D.α D.Q (1/32) * D.L^(1-D.α) * ‖u-v‖))
      (fun z : Point => fluctuation G (fun x => E f (x,z.2) - E g (x,z.2)) (W.ω s*z.1)) := by
  intro E f g
  let P := (correction G W D hw).series K
  let z := removeMean G K W (domain ε) m (P.sum u - P.sum v)
  have hf : Measurable f := by
    unfold f
    rw [slice_eq]
    exact field_measurable _ _
  have hg : Measurable g := by
    unfold g
    rw [slice_eq]
    exact field_measurable _ _
  have hz := (correction_difference D hq hw hu hv).2 {j | j ≠ 0}
  apply ((graph_bound ha he he' z s).enlarge
    (mul_le_mul_of_nonneg_left hz (mul_nonneg (by positivity) (W.w_pos _).le))).congr
  intro q hq'
  let y : domain ε := ⟨q.2,bands_eq_domain ε ▸ hq'.2⟩
  have h := (correction_fluctuation D hq hw hu hv hf hg
    (represents ha hru s) (represents ha hrv s) y).1 (W.ω s*q.1)
  exact (((graph_observe ha z s (W.ω s*q.1) y).trans (congrArg Complex.re h)).trans
    (Complex.ofReal_re _)).symm

end GsqgSingular.GraphLevel.Lattice
