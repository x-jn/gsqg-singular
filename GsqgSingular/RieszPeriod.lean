/- Jianuo Xu. CC BY 4.0. The tiling argument follows the two-dimensional
   versions of Gsqg/HeatKernel.lean and Gsqg/FlowTorus.lean by Jianuo Xu,
   x-jn/gsqg-blowup, commit 5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.RieszShear
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

/-!
# Periodization of the two frozen kernels

The zero horizontal frequency is periodized after pairing the strip
and its reflection. At nonzero horizontal frequency the kernel itself
is integrable. All transforms here use ordinary length measure.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped ENNReal Topology
namespace GsqgSingular.Riesz

variable {L δ q k ε : ℝ} {ν : Measure ℝ} {φ f : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev segment (L : ℝ) := Icc (-(L/2)) (L/2)

private def tile1 (L : ℝ) (j : ℤ) := (· + (j:ℝ)*L) '' Ioc (-(L/2)) (L/2)

private theorem tile1_mem (L : ℝ) (x : ℝ) (j : ℤ) :
    x ∈ tile1 L j ↔ x-j • L ∈ Ioc (-(L/2)) (L/2) := by
  rw [zsmul_eq_mul]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [add_sub_cancel_right]
  exact fun h => ⟨_,h,sub_add_cancel _ _⟩

private theorem tile1_unique (hL : 0 < L) (x : ℝ) : ∃! j : ℤ, x ∈ tile1 L j := by
  simpa only [tile1_mem,show -(L/2)+L = L/2 by ring] using
    existsUnique_sub_zsmul_mem_Ioc hL x (-(L/2))

theorem line_tile_sum (hL : 0 < L) {g : ℝ → E} (hi : Integrable g) :
    HasSum (fun j : ℤ => ∫ x in segment L, g (x+(j:ℝ)*L)) (∫ x, g x) := by
  have hm (j : ℤ) : MeasurableSet (tile1 L j) :=
    (measurableEmbedding_addRight _).measurableSet_image' measurableSet_Ioc
  have hd : Pairwise (Function.onFun Disjoint (tile1 L)) := by
    intro i j hne
    exact disjoint_left.mpr fun x hi hj => hne ((tile1_unique hL x).unique hi hj)
  have hc : ⋃ j : ℤ, tile1 L j = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (tile1_unique hL x).exists
  have h := hasSum_integral_iUnion hm hd hi.integrableOn
  rw [hc,setIntegral_univ] at h
  refine h.congr_fun fun j => ?_
  rw [tile1,(measurePreserving_add_right volume ((j:ℝ)*L)).setIntegral_image_emb
    (measurableEmbedding_addRight _) g,segment,setIntegral_congr_set Ioc_ae_eq_Icc]

omit [NormedSpace ℝ E] in
/-- Absolute summability almost everywhere and integrability of a series
from summability of the L¹ norms. -/
theorem series_control [CompleteSpace E] {ι : Type*} [Countable ι]
    {μ : Measure ℝ} {F : ι → ℝ → E} (hi : ∀ i, Integrable (F i) μ)
    (hs : Summable fun i => ∫ x, ‖F i x‖ ∂μ) :
    (∀ᵐ x ∂μ, Summable (fun i => ‖F i x‖)) ∧
      Integrable (fun x => ∑' i, F i x) μ := by
  have hm (i : ι) := (hi i).aestronglyMeasurable.eNorm
  have hfin : (∫⁻ x, ∑' i, ‖F i x‖ₑ ∂μ) < ∞ := by
    have he (i : ι) : (∫⁻ x, ‖F i x‖ₑ ∂μ) = ‖∫ x, ‖F i x‖ ∂μ‖ₑ := by
      dsimp [eNorm]
      rw [lintegral_coe_eq_integral _ (hi i).norm,ENNReal.coe_nnreal_eq,coe_nnNorm,
        Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [coe_nnNorm]
    rw [lintegral_tsum hm,funext he]
    exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs))
  have hsum : ∀ᵐ x ∂μ, Summable (fun i => ‖F i x‖) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hfin.ne] with x hx
    exact tsum_eNorm_ne_top_iff_summable_norm.mp hx.ne
  refine ⟨hsum,?_,lt_of_le_of_lt (lintegral_mono fun _ => eNorm_tsum_le_tsum_eNorm) hfin⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f:=fun s : Finset ι => fun x => ∑ i ∈ s, F i x) ?_ ?_
  · exact fun s => (integrable_finsetSum s (f:=F) fun i _ => hi i).aestronglyMeasurable
  · exact hsum.mono fun _ hx => hx.of_norm.hasSum

def periodFold (L : ℝ) (f : ℝ → ℝ) (v : ℝ) := ∑' j : ℤ, f (v+(j:ℝ)*L)

theorem periodFold_periodic (L : ℝ) (f : ℝ → ℝ) : Function.Periodic (periodFold L f) L := by
  intro x
  unfold periodFold
  simpa only [Equiv.coe_addLeft,Int.cast_add,Int.cast_one,add_mul,one_mul,add_assoc] using
    (Equiv.addLeft (1:ℤ)).tsum_eq (fun j : ℤ => f (x+(j:ℝ)*L))

theorem periodFold_exists (hL : 0 < L) (hi : Integrable f) :
    (∀ᵐ y ∂volume.restrict (segment L), Summable (fun j : ℤ => ‖f (y+(j:ℝ)*L)‖)) ∧
      IntegrableOn (periodFold L f) (segment L) :=
  series_control (F:=fun j : ℤ => fun y => f (y+(j:ℝ)*L))
    (fun j => (hi.comp_add_right ((j:ℝ)*L)).integrableOn) (line_tile_sum hL hi.norm).summable

theorem periodFold_integral (hL : 0 < L) (hi : Integrable f) :
    (∫ y in segment L, periodFold L f y) = ∫ y, f y :=
  ((integral_tsum_of_summable_integral_norm
    (F:=fun j : ℤ => fun y => f (y+(j:ℝ)*L))
    (fun j => (hi.comp_add_right ((j:ℝ)*L)).integrableOn)
    (line_tile_sum hL hi.norm).summable).symm.trans (line_tile_sum hL hi).tsum_eq)

theorem wave_period (hper : δ*L = 2*π) (n j : ℤ) (x : ℝ) :
    wave (δ*n) (x+(j:ℝ)*L) = wave (δ*n) x := by
  unfold wave
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨-(n*j),?_⟩
  have he : (δ:ℂ) * L = 2 * (π:ℂ) := by exact_mod_cast hper
  push_cast
  linear_combination -Complex.I * (n:ℂ) * (j:ℂ) * he

theorem periodFold_transform (hL : 0 < L) (hper : δ*L = 2*π) (n : ℤ)
    (hi : Integrable (fun y => wave (δ*n) y * (f y:ℂ))) :
    (∫ y in segment L, wave (δ*n) y * (periodFold L f y:ℂ)) =
      ∫ y, wave (δ*n) y * (f y:ℂ) := by
  have h := integral_tsum_of_summable_integral_norm
    (F:=fun j : ℤ => fun y => wave (δ*n) (y+(j:ℝ)*L) * (f (y+(j:ℝ)*L):ℂ))
    (fun j => (hi.comp_add_right ((j:ℝ)*L)).integrableOn) (line_tile_sum hL hi.norm).summable
  refine Eq.trans ?_ (h.symm.trans (line_tile_sum hL hi).tsum_eq)
  simp only [wave_period hper,periodFold,Complex.ofReal_tsum,tsum_mul_left]

/-- The positive horizontal block in (fs:periodic). -/
def periodicBlock (q L k : ℝ) := periodFold L (block q k)

/-- The zero horizontal block is the periodization of the shear itself. -/
def periodicU (ν : Measure ℝ) (q L : ℝ) := periodFold L (Band.U ν q)

theorem periodicBlock_integrable (hq : q ∈ Ioo (0:ℝ) 1) (hL : 0 < L) (hk : k ≠ 0) :
    IntegrableOn (periodicBlock q L k) (segment L) :=
  (periodFold_exists hL (block_integrable hq hk)).2

theorem periodicBlock_transform (hq : q ∈ Ioo (0:ℝ) 1) (hL : 0 < L)
    (hper : δ*L = 2*π) (hk : k ≠ 0) (n : ℤ) :
    (∫ y in segment L, wave (δ*n) y * (periodicBlock q L k y:ℂ)) =
      (multiplier q k (δ*n):ℂ) :=
  (periodFold_transform hL hper n (block_transform_integrable hq hk _)).trans
    (block_transform hq hk _)

theorem periodicU_integrable [IsFiniteMeasure ν] (hq : q ∈ Ioo (0:ℝ) 1)
    (hL : 0 < L) (p : Band.Profile ε ν) : IntegrableOn (periodicU ν q L) (segment L) :=
  (periodFold_exists hL (U_integrable hq p)).2

theorem periodicU_zero [IsFiniteMeasure ν] (hq : q ∈ Ioo (0:ℝ) 1)
    (hL : 0 < L) (p : Band.Profile ε ν) : (∫ y in segment L, periodicU ν q L y) = 0 :=
  (periodFold_integral hL (U_integrable hq p)).trans (U_mean_zero hq p)

theorem periodicU_transform [IsFiniteMeasure ν] (hq : q ∈ Ioo (0:ℝ) 1)
    (hL : 0 < L) (hper : δ*L = 2*π) (p : Band.Profile ε ν) (n : ℤ) :
    (∫ y in segment L, wave (δ*n) y * (periodicU ν q L y:ℂ)) =
      (∫ z, wave (δ*n) z - wave (δ*n) (-z) ∂ν) * (multiplier q 0 (δ*n):ℂ) :=
  (periodFold_transform hL hper n (U_wave_integrable hq p _)).trans (U_transform hq p _)

theorem periodicU_bump_transform (hq : q ∈ Ioo (0:ℝ) 1)
    (hL : 0 < L) (hper : δ*L = 2*π) (p : Band.Bump ε φ) (n : ℤ) :
    (∫ y in segment L, wave (δ*n) y * (periodicU (Band.density φ) q L y:ℂ)) =
      (∫ y in segment L, wave (δ*n) y *
        (periodFold L (fun z => -deriv (Band.b φ) z) y:ℂ)) * (multiplier q 0 (δ*n):ℂ) := by
  let _ := p.probability
  have hi : Integrable (fun z => -deriv (Band.b φ) z) := by
    have he : (fun z => -deriv (Band.b φ) z) = fun z => φ z ^ 2 - φ (-z) ^ 2 := by
      funext z
      rw [(p.b_deriv z).deriv,neg_sub]
    rw [he]
    exact p.integrable.sub p.integrable.comp_neg
  have hw : Integrable (fun z => wave (δ*n) z * ((-deriv (Band.b φ) z:ℝ):ℂ)) := by
    have hm : Measurable (wave (δ*n)) := by unfold wave; fun_prop
    exact hi.norm.mono' (hm.aestronglyMeasurable.mul hi.ofReal.aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [norm_mul,wave_norm,one_mul,Complex.norm_real])
  rw [periodicU,periodFold_transform hL hper n (U_wave_integrable hq p.profile _),
    U_bump_transform hq p,periodFold_transform hL hper n hw]

end GsqgSingular.Riesz
