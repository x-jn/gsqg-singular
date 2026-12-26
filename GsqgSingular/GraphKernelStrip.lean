/- Adapted from Jianuo Xu, x-jn/gsqg-blowup, Gsqg/Kernel.lean and
   Gsqg/Multilinear.lean, commit 5315524442723829cee65b04dccfa85617ac1f0a.
   CC BY 4.0. The exponent and number of free inputs have changed. -/
module

public import GsqgSingular.GraphKernel
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

/-!
# Integrable majorants on the full, horizontally unbounded strip

A single unweighted input leaves a singularity of order α. Its local mass
is finite for α < 2 and the far horizontal tail is integrable for α > 1.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology

namespace GsqgSingular.GraphKernel

variable {α R A : ℝ}

abbrev slab (A : ℝ) : Measure Point :=
  (volume : Measure ℝ).prod (volume.restrict (Icc (-A) A))

abbrev strip := slab 3

def majorant (α : ℝ) (z : Point) : ℝ := PV.radius z ^ (-α)

theorem majorant_nonneg (α : ℝ) (z : Point) : 0 ≤ majorant α z :=
  Real.rpow_nonneg (PV.radius_nonneg _) _

theorem majorant_measurable (α : ℝ) : Measurable (majorant α) :=
  PV.radius_continuous.measurable.pow_const _

theorem slab_le (A : ℝ) : slab A ≤ volume := by
  change _ ≤ (volume : Measure ℝ).prod volume
  simpa only [Measure.restrict_univ, slab] using
    (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      univ (Icc (-A) A)).trans_le Measure.restrict_le_self

theorem ae_axis (A : ℝ) : ∀ᵐ z ∂slab A, z.1 ≠ 0 :=
  (Measure.quasiMeasurePreserving_fst.ae
    ((Set.countable_singleton (0:ℝ)).ae_notMem volume))

/-- Horizontal majorant beyond a free splitting radius, also used with
R = |v| for the full horizontal integral at nonzero separation. -/
def tail (α R : ℝ) (r : ℝ) := (max R ‖r‖) ^ (-α)

def tailMass (α R : ℝ) := 2 * (1 + 1 / (α-1)) * R ^ (1-α)

theorem tail_mass (ha : 1 < α) (hR : 0 < R) :
    Integrable (tail α R) ∧ (∫ x, tail α R x) = tailMass α R := by
  let g : ℝ → ℝ := fun y ↦ (max R y) ^ (-α)
  have hlo : EqOn g (fun _ ↦ R ^ (-α)) (Ioc 0 R) := by
    intro x hx
    simp [g, max_eq_left hx.2]
  have hhi : EqOn g (fun x ↦ x ^ (-α)) (Ioi R) := by
    intro x hx
    simp [g, max_eq_right (mem_Ioi.mp hx).le]
  have h0 : IntegrableOn g (Ioc 0 R) :=
    (integrableOn_const (C := R ^ (-α))).congr_fun hlo.symm measurableSet_Ioc
  have htail : IntegrableOn g (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt (a := -α) (by linarith) hR).congr_fun hhi.symm measurableSet_Ioi
  unfold tail tailMass
  constructor
  · rw [integrable_fun_norm_addHaar volume (f := g)]
    simpa using
      (show IntegrableOn g (Ioi 0) by rw [← Ioc_union_Ioi_eq_Ioi hR.le]; exact h0.union htail)
  · rw [integral_fun_norm_addHaar volume g]
    simp only [Module.finrank_self, Nat.sub_self, pow_zero, one_smul, Real.volume_real_ball
      (show (0 : ℝ) ≤ 1 by norm_num), mul_one, smul_eq_mul, one_mul]
    rw [← Ioc_union_Ioi_eq_Ioi hR.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h0 htail,
      setIntegral_congr_fun measurableSet_Ioc hlo, setIntegral_congr_fun measurableSet_Ioi hhi,
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hR.le, sub_zero,
      integral_Ioi_rpow_of_lt (by linarith) hR,
      show -α + 1 = 1 - α by ring]
    have hp : R * R ^ (-α) = R ^ (1-α) := by
      rw [mul_comm, ← Real.rpow_add_one hR.ne', neg_add_eq_sub]
    rw [hp, show (1 - α) = -(α - 1) by ring, neg_div_neg_eq]
    ring

theorem majorant_le_tail (ha : 1 < α) (hR : 0 < R) {z : Point}
    (hz : R ≤ PV.radius z) : majorant α z ≤ tail α R z.1 := by
  have h : ‖z.1‖ ≤ PV.radius z := by
    rw [Real.norm_eq_abs]
    exact abs_first_le_radius _ _
  exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hR (le_max_left _ _))
    (max_le hz h) (by linarith)

theorem majorant_integrable (ha : 1 < α) (hb : α < 2) (A : ℝ) :
    Integrable (majorant α) (slab A) := by
  have hn : Integrable ((PV.core 1).indicator (majorant α)) (slab A) :=
    ((PV.near_integrable hb zero_lt_one).integrable_indicator
      (PV.core_measurable _)).mono_measure (slab_le A)
  have ht : Integrable (fun z : Point => tail α 1 z.1) (slab A) :=
    (tail_mass ha zero_lt_one).1.comp_fst _
  refine (hn.add ht).mono' (majorant_measurable _).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply, Real.norm_of_nonneg (majorant_nonneg α z)]
  by_cases hz : z ∈ PV.core 1
  · rw [indicator_of_mem hz]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (le_max_of_le_left zero_le_one) _)
  · rw [indicator_of_notMem hz, zero_add]
    exact majorant_le_tail ha zero_lt_one (not_le.mp hz).le

theorem potential_integrable_slab (ha : 1 < α) (hb : α < 2) (c A : ℝ) :
    Integrable (Function.uncurry (potential α c)) (slab A) := by
  exact ((majorant_integrable ha hb A).const_mul c).congr
    (Eventually.of_forall fun z => by simp [Function.uncurry, potential, rpow_radius, majorant])

theorem cutoff_integrable_slab (ha : 1 < α) (hb : α < 2) {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) (hbound : ∀ v, |ρ v| ≤ 1) (d c A : ℝ) :
    Integrable (Function.uncurry (cutoff ρ d α c)) (slab A) := by
  refine (potential_integrable_slab ha hb c A).mono
    (cutoff_measurable hρ d α c).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  simp only [Function.uncurry, cutoff, norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left (abs_nonneg _) (hbound _)).trans (hbound _))

theorem potential_integrable_slice (ha : 1 < α) (hb : α < 2) (c A : ℝ) :
    Integrable (fun r => ∫ v in Icc (-A) A, |potential α c r v|) :=
  (potential_integrable_slab ha hb c A).abs.integral_prod_left

theorem cutoff_integrable_slice (ha : 1 < α) (hb : α < 2) {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) (hbound : ∀ v, |ρ v| ≤ 1) (d c A : ℝ) :
    Integrable (fun r => ∫ v in Icc (-A) A, |cutoff ρ d α c r v|) :=
  (cutoff_integrable_slab ha hb hρ hbound d c A).abs.integral_prod_left

/-- Uniform O(d^(1-α)) bound when R = d/2. -/
theorem integral_tail (ha : 1 < α) (hR : 0 < R) :
    (∫ z : Point, tail α R z.1 ∂strip) = 6 * tailMass α R := by
  rw [integral_prod _ ((tail_mass ha hR).1.comp_fst _)]
  simp only [setIntegral_const, smul_eq_mul, integral_const_mul, (tail_mass ha hR).2]
  norm_num [Real.volume_real_Icc]

theorem horizontal_majorant (ha : 1 < α) {v : ℝ} (hv : v ≠ 0) :
    Integrable (fun r : ℝ => majorant α (r,v)) ∧
    (∫ r : ℝ, majorant α (r,v)) ≤ tailMass α |v| := by
  have ht := tail_mass ha (abs_pos.mpr hv)
  have h (r : ℝ) := majorant_le_tail ha (abs_pos.mpr hv) (abs_second_le_radius r v)
  have hi : Integrable (fun r : ℝ => majorant α (r,v)) :=
    ht.1.mono' ((majorant_measurable _).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun r => by
        rw [Real.norm_of_nonneg (majorant_nonneg ..)]
        exact h r)
  exact ⟨hi, (integral_mono hi ht.1 h).trans_eq ht.2⟩

/-- Deleting a disk before differentiating incurs the stated power
uniformly over all pointwise dominated integrands. -/
theorem core_error {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hb : α < 2) (hR : 0 < R) {B : ℝ} (hB : 0 ≤ B)
    {f : Point → F} (hf : ∀ᵐ z ∂strip, ‖f z‖ ≤ B * majorant α z) :
    ‖∫ z in PV.core R, f z ∂strip‖ ≤ B * PV.nearMass α R := by
  have hi := PV.near_integrable hb hR
  rw [← PV.near_integral hb hR, ← integral_const_mul]
  have hs := Measure.restrict_mono_measure (slab_le 3) (PV.core R)
  have h : Integrable (fun z => B * majorant α z) (volume.restrict (PV.core R)) := hi.const_mul B
  refine (norm_integral_le_of_norm_le (h.mono_measure hs)
    (ae_restrict_of_ae hf)).trans ?_
  exact integral_mono_measure hs (Eventually.of_forall fun z =>
    mul_nonneg hB (majorant_nonneg _ z)) h

/-- Return from `v=y-y'` to the original coordinates, using the zero
extension of the integrand outside the profile. -/
theorem physical_coordinates {y : ℝ} {E : Set ℝ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {F : Point → V}
    (hF : Integrable F strip) (hs : ∀ z, F z ≠ 0 → y-z.2 ∈ E)
    (hE : ∀ t ∈ E, |y-t| ≤ 3) :
    (∫ z, F z ∂strip) = ∫ r : ℝ, ∫ t in E, F (r, y-t) := by
  rw [integral_prod _ hF]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  have h₁ : ∀ v ∉ Icc (-3 : ℝ) 3, F (r,v) = 0 := by
    intro v hv
    by_contra h
    have h' := hE _ (hs (r,v) h)
    apply hv
    exact abs_le.mp (by simpa using h')
  have h₂ : ∀ t ∉ E, F (r,y-t) = 0 := by
    intro t ht
    by_contra h
    exact ht (by simpa using hs (r,y-t) h)
  dsimp only
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
    setIntegral_eq_integral_of_forall_compl_eq_zero h₂]
  exact (integral_sub_left_eq_self (fun v => F (r,v)) volume y).symm

end GsqgSingular.GraphKernel
