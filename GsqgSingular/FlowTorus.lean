/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/FlowTorus.lean and the
   periodization argument of Gsqg/HeatKernel.lean, commit
   5315524442723829cee65b04dccfa85617ac1f0a. CC BY 4.0. -/
module

public import GsqgSingular.FlowJacobian
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

/-!
# Area preservation on the angular torus and passive strip masses

Although the lifted flow preserves area, its image of the period square
need not be the square. Here we use lattice equivariance and sum a single
half-open tile over all translations to justify the periodic integral
identity needed in ou:local and the strip estimates of §6.
-/

noncomputable section
namespace GsqgSingular.FlowTorus

open MeasureTheory Set GsqgSingular.Quotient GsqgSingular.TorusFlow GsqgSingular.FlowJacobian
open scoped Real ENNReal ContDiff

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

variable {α S : ℝ} {f : Field} {θ : Path} {u : Velocity}

namespace Tiling

local instance planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

private def base : Set Point := Ico (-π) π ×ˢ Ico (-π) π

private def tile (j : Mode) : Set Point := (· + lattice j) '' base

private theorem base_measurable : MeasurableSet base := measurableSet_Ico.prod measurableSet_Ico

private theorem base_eq : base =ᵐ[volume] cell := by
  rw [cell, Icc_prod_eq, Measure.volume_eq_prod ℝ ℝ]
  exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc

private theorem tile_measurable (j : Mode) : MeasurableSet (tile j) :=
  (measurableEmbedding_addRight _).measurableSet_image' base_measurable

private theorem tile_cover : ⋃ j, tile j = univ := by
  apply eq_univ_of_forall
  intro x
  let w := GsqgSingular.Quotient.project x
  let y := GsqgSingular.Quotient.rep w
  have hy : y ∈ base := by
    have hb (a : GsqgSingular.Quotient.Circle) :
        (AddCircle.equivIco (2 * π) (-π) a).val ∈ Ico (-π) π := by
      simpa only [show -π + 2 * π = π by ring] using
        (AddCircle.equivIco (2 * π) (-π) a).property
    exact ⟨hb w.1, hb w.2⟩
  have he : GsqgSingular.Quotient.project x = GsqgSingular.Quotient.project y :=
    (GsqgSingular.Quotient.project_rep w).symm
  obtain ⟨j,hj⟩ := (GsqgSingular.Quotient.project_eq_iff x y).mp he
  exact mem_iUnion.mpr ⟨j,y,hy,(sub_eq_iff_eq_add'.mp hj.symm).symm⟩

private theorem disjoint_tiles : Pairwise (Function.onFun Disjoint tile) := by
  intro j l hne
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hp := congrArg GsqgSingular.Quotient.project he
  simp only [map_add, GsqgSingular.Quotient.project_lattice, add_zero] at hp
  have hi {a b : ℝ} (ha : a ∈ Ico (-π) π) (hb : b ∈ Ico (-π) π)
      (h : (a : GsqgSingular.Quotient.Circle) = (b : GsqgSingular.Quotient.Circle)) : a = b := by
    have hb' : -π + 2*π = π := by ring
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2*π) (a := -π)
      (by rwa [hb']) (by rwa [hb'])).mp h
  have hxy : y = x := Prod.ext (hi hy.1 hx.1 (congrArg Prod.fst hp))
    (hi hy.2 hx.2 (congrArg Prod.snd hp))
  rw [hxy] at he
  have heq := add_left_cancel he
  apply hne
  have hc {n m : ℤ} (h : 2 * π * n = 2 * π * m) : m = n := by
    exact_mod_cast (mul_left_cancel₀ Real.two_pi_pos.ne' h).symm
  exact Prod.ext (hc (congrArg Prod.fst heq)) (hc (congrArg Prod.snd heq))

private theorem tile_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Point → V}
    (hg : Integrable g) :
    HasSum (fun j : Mode ↦ ∫ z in cell, g (z + lattice j)) (∫ z, g z) := by
  have h := hasSum_integral_iUnion tile_measurable disjoint_tiles hg.integrableOn
  rw [tile_cover, setIntegral_univ] at h
  have he (j : Mode) : (∫ z in tile j, g z) = ∫ z in cell, g (z + lattice j) := by
    rw [tile, (measurePreserving_add_right volume (lattice j)).setIntegral_image_emb
      (measurableEmbedding_addRight _) g base, setIntegral_congr_set base_eq]
  simpa only [he] using h

/-- Unfolding a periodized integral, including the absolute summability
needed to interchange integration and the image sum. -/
theorem unfold_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : Point → E} (hF : Integrable F) :
    Summable (fun j : Mode ↦ ∫ z in cell, ‖F (z + lattice j)‖) ∧
    (∫ z in cell, ∑' j : Mode, F (z + lattice j)) = ∫ z, F z := by
  have hs := (tile_sum hF.norm).summable
  exact ⟨hs, ((integral_tsum_of_summable_integral_norm
    (fun j ↦ (hF.comp_add_right (lattice j)).integrableOn) hs).symm.trans (tile_sum hF).tsum_eq)⟩

end Tiling

def tile : Set Point := Ioc (-π) π ×ˢ Ioc (-π) π

theorem tile_measurable : MeasurableSet tile := measurableSet_Ioc.prod measurableSet_Ioc

theorem tile_ae : tile =ᵐ[volume] cell := by
  rw [cell, Icc_prod_eq, Measure.volume_eq_prod ℝ ℝ]
  exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ioc_ae_eq_Icc

theorem project_preserving :
    MeasurePreserving project (volume.restrict cell) volume := by
  have h := AddCircle.measurePreserving_mk (2 * π) (-π)
  rw [show -π + 2 * π = π by ring] at h
  have hp := h.prod h
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← Measure.volume_eq_prod] at hp
  rw [← Measure.restrict_congr_set tile_ae]
  exact hp

theorem unique_tile (x : Point) : ∃! k : Mode, x - lattice k ∈ tile := by
  have hr (t : ℝ) : ∃! n : ℤ, t - 2 * π * n ∈ Ioc (-π) π := by
    simpa only [zsmul_eq_mul, mul_comm _ (2 * π), show -π + 2 * π = π by ring] using
      existsUnique_sub_zsmul_mem_Ioc Real.two_pi_pos t (-π)
  obtain ⟨j,hj,huj⟩ := hr x.1
  obtain ⟨l,hl,hul⟩ := hr x.2
  exact ⟨(j,l),⟨hj,hl⟩,fun p hp => Prod.ext (huj p.1 hp.1) (hul p.2 hp.2)⟩

theorem tile_sum {E : Type*} [NormedAddCommGroup E] {g : Point → E}
    (hg : Periodic g) (x : Point) : (∑' k, tile.indicator g (x + lattice k)) = g x := by
  obtain ⟨j,hj,huniq⟩ := unique_tile x
  rw [← (Equiv.neg Mode).tsum_eq (fun k => tile.indicator g (x + lattice k))]
  have he (k : Mode) : x + lattice (-k) = x - lattice k := by
    ext <;> simp [lattice, sub_eq_add_neg]
  rw [tsum_eq_single j]
  · rw [Equiv.neg_apply, indicator_of_mem ((he j).symm ▸ hj), hg x (-j)]
  · intro k hk
    rw [Equiv.neg_apply, he]
    exact indicator_of_notMem (fun h => hk (huniq k h)) _

/-- Change of variables on the closed square for arbitrary integrable
periodic observables, including ones with no specified values on the seams. -/
theorem integral_flow_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : Solves α f S θ u) (a b : Icc 0 S)
    {g : Point → E} (hg : Periodic g) (hi : IntegrableOn g cell) :
    (∫ x in cell, g (flow (of_solves h) a b x)) = ∫ x in cell, g x := by
  have ht : IntegrableOn g tile := by rwa [integrableOn_congr_set_ae tile_ae]
  have hi' := (integrable_indicator_iff tile_measurable).mpr ht
  have hp := measurableFlow_preserving h a b
  have hcomp : Integrable (tile.indicator g ∘ flow (of_solves h) a b) :=
    (hp.integrable_comp_emb (measurableFlow h a b).measurableEmbedding).mpr hi'
  have hs := (Tiling.unfold_integral hcomp).2
  have he : (∫ x, (tile.indicator g ∘ flow (of_solves h) a b) x) = ∫ x, tile.indicator g x :=
    hp.integral_comp' _
  rw [he, integral_indicator tile_measurable, setIntegral_congr_set tile_ae] at hs
  simpa only [Function.comp_apply, flow_lattice, tile_sum hg] using hs

theorem passive_integral (h : Solves α f S θ u) (a b : Icc 0 S)
    {q : Path} (hq : UniformDecay.Regular S q)
    (he : ∀ r ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun s => q s x)
      (-(fderiv ℝ (q r) x (u r x))) (Icc 0 S) r)
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    (∫ x in cell, φ (q b x)) = ∫ x in cell, φ (q a x) := by
  rw [passive_pullback (of_solves h) a b hq.smooth he]
  exact integral_flow_cell h b a (g := φ ∘ q a)
    (fun x k => congrArg φ (hq.periodic _ a.property x k))
    ((hφ.comp (hq.slice a.property).1.continuous).continuousOn.integrableOn_compact
      Gradient.cell_compact)

theorem passive_L1 (h : Solves α f S θ u) (a b : Icc 0 S)
    {q : Path} (hq : UniformDecay.Regular S q)
    (he : ∀ r ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun s => q s x)
      (-(fderiv ℝ (q r) x (u r x))) (Icc 0 S) r) :
    (∫ x in cell, |q b x|) = ∫ x in cell, |q a x| :=
  passive_integral h a b hq he abs continuous_abs

theorem passive_L2 (h : Solves α f S θ u) (a b : Icc 0 S)
    {q : Path} (hq : UniformDecay.Regular S q)
    (he : ∀ r ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun s => q s x)
      (-(fderiv ℝ (q r) x (u r x))) (Icc 0 S) r) :
    (∫ x in cell, (q b x)^2) = ∫ x in cell, (q a x)^2 :=
  passive_integral h a b hq he (fun r => r^2) (continuous_id.pow 2)

theorem scalar_invariant (h : Solves α f S θ u) (a b : Icc 0 S)
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    (∫ x in cell, φ (θ b x)) = ∫ x in cell, φ (θ a x) :=
  passive_integral h a b ⟨h.positive,h.smooth,h.periodic⟩ h.transport φ hφ

theorem mean_invariant (h : Solves α f S θ u) (b : Icc 0 S) :
    (∫ x in cell, θ b x) = ∫ x in cell, f x := by
  have he := scalar_invariant h (start (of_solves h)) b id continuous_id
  simpa [start, h.initial] using he

theorem projected_periodic (h : Solves α f S θ u) (a b : Icc 0 S) :
    Periodic (project ∘ flow (of_solves h) a b) := by
  intro x k
  simp only [Function.comp_apply, flow_lattice, map_add, project_lattice, add_zero]

theorem projected_continuous (h : Solves α f S θ u) (a b : Icc 0 S) :
    Continuous (descend (project ∘ flow (of_solves h) a b)) :=
  (continuous_descend_iff (projected_periodic h a b)).mpr
    (project_quotient.continuous.comp (FlowSmooth.flow_smooth (of_solves h) h.velocitySmooth a b).continuous)

/-- Two-time flow on the product of the angular circles. -/
def torusFlow (h : Solves α f S θ u) (a b : Icc 0 S) : Torus ≃ₜ Torus where
  toFun := descend (project ∘ flow (of_solves h) a b)
  invFun := descend (project ∘ flow (of_solves h) b a)
  left_inv z := by
    change descend (project ∘ flow (of_solves h) b a) (project (flow (of_solves h) a b (rep z))) = z
    rw [descend_project (projected_periodic h b a)]
    exact (congrArg project ((flow (of_solves h) a b).symm_apply_apply (rep z))).trans (project_rep z)
  right_inv z := by
    change descend (project ∘ flow (of_solves h) a b) (project (flow (of_solves h) b a (rep z))) = z
    rw [descend_project (projected_periodic h a b)]
    exact (congrArg project ((flow (of_solves h) b a).symm_apply_apply (rep z))).trans (project_rep z)
  continuous_toFun := projected_continuous h a b
  continuous_invFun := projected_continuous h b a

theorem torusFlow_project (h : Solves α f S θ u) (a b : Icc 0 S) (x : Point) :
    torusFlow h a b (project x) = project (flow (of_solves h) a b x) :=
  descend_project (projected_periodic h a b) x

theorem torusFlow_trans (h : Solves α f S θ u) (a b c : Icc 0 S) (z : Torus) :
    torusFlow h b c (torusFlow h a b z) = torusFlow h a c z := by
  obtain ⟨x,rfl⟩ := project_quotient.surjective z
  rw [torusFlow_project, torusFlow_project, torusFlow_project, flow_trans]

theorem torusFlow_transport (h : Solves α f S θ u) (a b : Icc 0 S) (z : Torus) :
    descend (θ b) (torusFlow h a b z) = descend (θ a) z := by
  obtain ⟨x,rfl⟩ := project_quotient.surjective z
  rw [torusFlow_project, descend_project (h.periodic _ b.property),
    descend_project (h.periodic _ a.property), flow_transport h a b x]

theorem set_volume (s : Set Torus) (hs : MeasurableSet s) :
    (∫ x in cell, (project ⁻¹' s).indicator 1 x) = volume.real s := by
  rw [integral_indicator_one (project_preserving.measurable hs), measureReal_def,
    project_preserving.measure_preimage hs.nullMeasurableSet]
  rfl

/-- The flow preserves angular area on the quotient, including measurable
sets that intersect the seams of the chosen square. -/
theorem torusFlow_preserving (h : Solves α f S θ u) (a b : Icc 0 S) :
    MeasurePreserving (torusFlow h a b) := by
  have hm := (torusFlow h a b).continuous.measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change volume.real ((torusFlow h a b) ⁻¹' s) = volume.real s
  rw [← set_volume _ (hm hs), ← set_volume _ hs]
  have hi : IntegrableOn ((project ⁻¹' s).indicator (1 : Field)) cell :=
    (integrableOn_const Gradient.cell_compact.measure_ne_top).indicator
      (project_preserving.measurable hs)
  have hp : Periodic ((project ⁻¹' s).indicator (1 : Field)) := by
    intro x k
    by_cases hx : project x ∈ s
    · rw [indicator_of_mem (show x + lattice k ∈ project ⁻¹' s by simpa using hx),
        indicator_of_mem (show x ∈ project ⁻¹' s from hx)]
      rfl
    · rw [indicator_of_notMem (show x + lattice k ∉ project ⁻¹' s by simpa using hx),
        indicator_of_notMem (show x ∉ project ⁻¹' s from hx)]
  rw [← integral_flow_cell h a b hp hi]
  exact integral_congr_ae (.of_forall fun x => by
    have hx : x ∈ project ⁻¹' (torusFlow h a b ⁻¹' s) ↔ flow (of_solves h) a b x ∈ project ⁻¹' s := by
      simp only [mem_preimage, torusFlow_project]
    dsimp only
    by_cases hz : flow (of_solves h) a b x ∈ project ⁻¹' s
    · rw [indicator_of_mem (hx.mpr hz), indicator_of_mem hz]
      rfl
    · rw [indicator_of_notMem (hx.not.mpr hz), indicator_of_notMem hz])

/-- The passive transport by the velocity of any classical solution
preserves smooth periodic data of mean zero. -/
theorem passive_datum (h : Solves α f S θ u) {g : Field} (hg : Datum g) (b : Icc 0 S) :
    Datum (passive (of_solves h) g b) := by
  have hr := passive_regular (of_solves h) h.velocitySmooth hg.regular
  refine ⟨hr.slice b.property, ?_⟩
  have hi := integral_flow_cell h b (start (of_solves h)) hg.regular.2
    (hg.regular.1.continuous.continuousOn.integrableOn_compact Gradient.cell_compact)
  rw [passive, back_eq _ b.property, mean]
  simpa only [Function.comp_apply, hi] using
    (show (((2 * π)^2)⁻¹ : ℝ) * (∫ x in cell, g (flow (of_solves h) b (start (of_solves h)) x)) = 0
      from by rw [hi]; exact hg.mean_zero)

end GsqgSingular.FlowTorus
