/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphLinear
public import GsqgSingular.GraphLevelResponseSelection

@[expose] public section

/-!
# The exact projected source and its tangent

The omitted carrier term occurs with the positive sign in the source.
Subtracting the tangent leaves the full periodic difference, the
exterior trace, and the second-order remainder at the carrier. The
constant term in the periodic potential is never charged as a source.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Horizontal.Weights Horizontal.StarProduct
open Propagator WeightedStep GraphLevel GraphLevel.ErrorMode
open Horizontal.Capped (Grid)

variable (p : Scale) {G : Grid} {E : Set ℝ} [CompactSpace E] {M : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {C K : ℝ} {ε : ℝ}

abbrev Layer (G : Grid) (ε : ℝ) (M : ℕ) := p.Path G (domain ε) M

section

variable (ι : Jet E M →L[ℝ] H)

@[simp] theorem energy_zero (k : ℝ) : p.energy ι k 0 = 0 := by
  have : Nonempty p.I := ⟨⟨0,right_mem_Icc.mpr (neg_nonpos.mpr p.duration.le)⟩⟩
  simp [p.energy_eq,part,Set.range_const]

@[simp] theorem jet_zero (k : ℝ) (j : ℕ) :
    p.jet k (0 : C(p.I,Jet E M)) j = 0 := by
  have : Nonempty p.I := ⟨⟨0,right_mem_Icc.mpr (neg_nonpos.mpr p.duration.le)⟩⟩
  simp [p.jet_eq,part,Set.range_const]

theorem line_zero (u : p.Path G E M) (i : ℤ) (h : p.mode u i = 0) :
    p.line ι u i = 0 := by
  simp [line,price,a,aj,h]

end

section

variable (ι : Jet (domain ε) M →L[ℝ] H)

theorem line_project (u : p.Layer G ε M) (i : ℤ) :
    p.line ι (project u) i ≤ p.line ι u i := by
  have h : coeff (project u) (G.freq i) = Mixed.nonzero (coeff u) (G.freq i) :=
    Mixed.ae_atoms_iff.mp (project_coeff u) i
  by_cases hz : G.freq i = 0
  · rw [p.line_zero ι (project u) i (by rw [mode,raw,h,hz,Mixed.nonzero_zero,p.rebase_zero])]
    exact p.line_nonneg _ _ _
  · rw [Mixed.nonzero_apply _ hz] at h
    simp only [line,price,a,aj,mode,raw,h,le_refl]

theorem bill_project (hc : 0 ≤ C) (hι : Dominated ι C) (u : p.Layer G ε M) :
    p.bill ι (project u) ≤ p.bill ι u :=
  (p.price_bounds ι hc hι _).1.tsum_le_tsum (p.line_project ι u) (p.price_bounds ι hc hι _).1

end

variable {D : Family ε M} (R : D.TorusResponse p.W G.measure)
    (ι : Jet (domain ε) M →L[ℝ] H) {r : ℝ}

def tangent (w z : p.Layer G ε M) := fderiv ℂ R.plane.p.sum w z

def periodicCost (D : Family ε M) (r : ℝ) :=
  Family.lipschitzCost M D.α D.Q r * D.L^(1-D.α)

def expansionCost (D : Family ε M) (r : ℝ) :=
  Series.constant M D.toKernelData.cost 8 r

theorem source_remainder (hr : 8*r < 1) (w z z' g g' e : p.Layer G ε M)
    (hz : ‖w‖ + (‖z‖ + ‖z'‖) ≤ r) :
    ‖(R.source w z g e - R.source w z' g' e) - project (p.tangent R w (z-z'))‖ ≤
      (expansionCost D r * (‖z‖ + ‖z'‖) + periodicCost D r) * ‖z-z'‖ + ‖g-g'‖ := by
  have hq := (R.plane.nonlinear.quadratic hr w z z' hz).2.2.2
  have hp := R.correction.periodic_difference hr
    ((norm_add_le w z).trans (by linarith [norm_nonneg z']))
    ((norm_add_le w z').trans (by linarith [norm_nonneg z]))
  rw [add_sub_add_left_eq_sub] at hp
  let Q := R.plane.p.sum
  let T := p.tangent R w (z-z')
  let H := R.series.sum
  have he : ((Q (w+z)-Q w + H (w+z) + g + e) -
      (Q (w+z')-Q w + H (w+z') + g' + e)) - T =
      (Q (w+z)-Q (w+z')-T) + (H (w+z)-H (w+z')) + (g-g') := by abel

  unfold Family.TorusResponse.source
  rw [← project_sub,← project_sub]
  refine (norm_project _).trans ?_
  change ‖((Q (w+z)-Q w + H (w+z) + g + e) -
      (Q (w+z')-Q w + H (w+z') + g' + e)) - T‖ ≤ _
  rw [he,add_mul]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hq hp)) le_rfl)

theorem source_increment (w z g g' e : p.Layer G ε M) :
    ‖R.source w z g e - R.source w z g' e‖ ≤ ‖g-g'‖ := by
  unfold Family.TorusResponse.source
  refine (project_contracts _ _).trans ?_
  rw [add_sub_add_right_eq_sub,add_sub_add_left_eq_sub]

theorem source_zero (hr : 8*r < 1) (w g e : p.Layer G ε M) (hw : ‖w‖ ≤ r) :
    ‖R.source w 0 g e‖ ≤ ‖g‖ + (periodicCost D r * ‖w‖ + ‖e‖) := by
  simpa only [norm_zero,add_zero,mul_zero,zero_add,periodicCost]
    using R.source_bound hr w 0 g e (by simpa using hw)

theorem source_price (hc : 0 ≤ C) (hι : Dominated ι C)
    (hr : 8*r < 1) (w z z' g g' e : p.Layer G ε M)
    (hz : ‖w‖ + (‖z‖ + ‖z'‖) ≤ r) :
    p.bill ι (R.source w z g e - R.source w z' g' e) ≤
      p.bill ι (p.tangent R w (z-z')) + p.sourceCost M C *
        ((expansionCost D r * (‖z‖ + ‖z'‖) + periodicCost D r) * ‖z-z'‖ + ‖g-g'‖) :=
  (p.bill_sub_le ι hc hι _ (project (p.tangent R w (z-z')))).trans
    (add_le_add (p.bill_project ι hc hι _)
      (mul_le_mul_of_nonneg_left (p.source_remainder R hr w z z' g g' e hz)
        (p.sourceCost_nonneg M hc)))

end GsqgSingular.FirstGraph.Scale
