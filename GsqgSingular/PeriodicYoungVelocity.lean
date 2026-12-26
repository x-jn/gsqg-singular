/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PeriodicYoungStream
public import GsqgSingular.GraphLevelTransfer

@[expose] public section

/-!
# Identification of the exterior stream with the physical velocity

On smooth periodic input the uncut stream is exactly the Fourier potential.
It is enough for the restricted input to agree with that input a.e. on
one cell. The rescaled convolution uses the full period, in both coordinates.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped ContDiff Topology Pointwise
namespace GsqgSingular.PeriodicYoung

local instance youngHaar : Measure.IsAddHaarMeasure (volume : Measure Point) := by
  rw [Measure.volume_eq_prod]
  infer_instance

variable {α δ L : ℝ} {f g : Field} {z : Point}

theorem potential_period (hδ : 0 < δ) (hL : δ*L = 2*π)
    (α : ℝ) (f : Field) (z : Point) :
    potential α δ f z = δ^(-α) * ∫ q in GraphLevel.periodCell L,
      GraphLevel.periodicKernel α δ (z.1-q.1) (z.2-q.2) * f (δ • q) := by
  let F := fun q : Point => f q * Riesz.periodicGreen α (δ • z - q)
  have he := Measure.setIntegral_comp_smul_of_pos volume F (GraphLevel.periodCell L) hδ
  have hr : Module.finrank ℝ Point = 2 := by rw [Module.finrank_prod,Module.finrank_self]
  rw [GraphLevel.periodCell_scale hδ hL,hr,smul_eq_mul] at he
  rw [potential,raw,← he,← integral_const_mul]
  refine setIntegral_congr_fun (GraphLevel.measurable_periodCell _) fun q _ => ?_
  change f (δ • q) * Riesz.periodicGreen α (δ • z - δ • q) =
    δ^(-α) * (δ^α * Riesz.periodicGreen α (δ • (z-q)) * f (δ • q))
  rw [smul_sub, rpow_neg hδ.le]
  have hn : δ^α ≠ 0 := (rpow_pos_of_pos hδ _).ne'
  field_simp

theorem cell_flip {F : Field} (hp : Periodic F) (x : Point)
    (hi : IntegrableOn F cell) (hj : IntegrableOn (fun q => F (x-q)) cell) :
    (∫ q in cell, F (x-q)) = ∫ q in cell, F q := by
  have he (g : Field) (hg : IntegrableOn g cell) :
      (∫ q in cell, g q) = ∫ r in GraphLevel.periodInterval (2*π),
        ∫ v in GraphLevel.periodInterval (2*π), g (r,v) := by
    rw [cell,Icc_prod_eq,GraphLevel.periodInterval,show 2*π/2 = π by ring,
      Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod,← Icc_prod_eq]
    exact hg
  have h₁ (r v : ℝ) : F (r+2*π,v) = F (r,v) := by simpa [lattice] using hp (r,v) (1,0)
  have h₂ (r : ℝ) : Function.Periodic (fun v => F (r,v)) (2*π) := by
    intro v
    simpa [lattice] using hp (r,v) (0,1)
  have h₃ : Function.Periodic (fun r =>
      ∫ v in GraphLevel.periodInterval (2*π), F (r,v)) (2*π) := by
    intro r
    simp only [h₁]
  rw [he _ hi,he _ hj,← GraphLevel.integral_flip two_pi_pos h₃ x.1]
  exact integral_congr_ae (Eventually.of_forall fun r =>
    GraphLevel.integral_flip two_pi_pos (h₂ (x.1-r)) x.2)

theorem raw_eq_synthesis (ha : 1 < α) (hb : α < 2) (hg : SmoothPeriodic g)
    (he : f =ᵐ[volume.restrict cell] g) :
    raw α f = Synthesis.potential α g := by
  funext x
  have hG := GraphLevel.torus_kernel ha hb
  let F := fun q => Riesz.periodicGreen α q * g (x-q)
  have hp : Periodic F := by
    intro q k
    unfold F
    rw [hG.periodic,show x-(q+lattice k)=x-q+lattice (-k) by
      simp only [lattice,Prod.fst_neg,Prod.snd_neg,Int.cast_neg,mul_neg]
      change x - (q + lattice k) = x - q + -lattice k
      abel,hg.2]
  have hi : IntegrableOn (fun q => F (x-q)) cell := by
    have hc : IsCompact ((x - ·) '' cell) :=
      (show IsCompact cell from isCompact_Icc).image (continuous_const.sub continuous_id)
    have h : IntegrableOn (fun q => Riesz.periodicGreen α (x-q)) cell :=
      (((volume : Measure Point).measurePreserving_sub_left x).integrableOn_image
        (measurableEmbedding_subLeft _)).mp (hG.locally.integrableOn_isCompact hc)
    simpa [F] using h.mul_continuousOn hg.1.continuous.continuousOn isCompact_Icc
  rw [← hG.synthesize hg]
  refine Eq.trans ?_ (cell_flip hp x (hG.integrable hg.1.continuous x) hi)
  refine integral_congr_ae ?_
  filter_upwards [he] with q hq
  unfold F
  rw [sub_sub_cancel,hq,mul_comm]

theorem stream_true_velocity (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hs : ∀ q ∈ cell, f q ≠ 0 → |q.2| ≤ δ/8) (hg : SmoothPeriodic g)
    (he : f =ᵐ[volume.restrict cell] g) (hz : 3/4 ≤ |z.2|) (hz' : |z.2| ≤ 5/4) :
    Synthesis.velocity α g (δ • z) =
      δ • GraphLevel.hamiltonian (fderiv ℝ (potential α δ f) z) := by
  rw [← stream_velocity ha hb hδ hd hs hz hz',Synthesis.velocity_as_potential hb.le hg,
    (stream_eq_near (α:=α) hδ hd hs hz hz').fderiv_eq,raw_eq_synthesis ha hb hg he]
  rfl

end GsqgSingular.PeriodicYoung
