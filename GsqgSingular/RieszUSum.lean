/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszUAverage

@[expose] public section

/-!
# Identification of the periodic shear correction

Both inputs to the paired kernel are nonzero for almost every source
point, since the profile is dominated by volume. The central integral
and all translated integrals exist for every observation point.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology ENNReal
namespace GsqgSingular.Riesz

variable {α q δ L y z ε : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

private theorem base_from_block (hq : q ∈ Ioo (0:ℝ) 1) {τ : ℝ → ℝ}
    (hm : Measurable τ) (hi : Integrable (fun z => block q 1 (τ z)) ν) :
    Integrable (fun z => Band.base q |τ z|) ν := by
  have ha := (Band.base_measurable q).comp ((continuous_abs.measurable).comp hm)
  refine (hi.add (integrable_const (Band.L q 1 0))).mono' ha.aestronglyMeasurable ?_
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_of_nonneg (Band.base_nonneg hq (abs_nonneg _))]
  by_cases h : τ z = 0
  · simpa [h,block,Band.G,Band.base] using Band.L_nonneg hq 1 0
  change Band.base q |τ z| ≤ block q 1 (τ z) + Band.L q 1 0
  rw [block,Band.G,ite_eq_right (abs_pos.mpr h).ne']
  rw [abs_one]
  linarith only [Band.L_anti hq 1 le_rfl (abs_nonneg (τ z))]

theorem U_pair_integrable (hq : q ∈ Ioo (0:ℝ) 1) (p : Band.Profile ε ν) (y : ℝ) :
    Integrable (fun z => pair q z y) ν := by
  obtain ⟨c,hc⟩ := p.dominated
  have hi := block_integrable hq one_ne_zero
  have h₁ := ((hi.comp_sub_left y).smul_measure (ENNReal.ofReal_ne_top (r:=c))).mono_measure hc
  have h₂ := ((hi.comp_add_left y).smul_measure (ENNReal.ofReal_ne_top (r:=c))).mono_measure hc
  exact (base_from_block hq (measurable_const.sub measurable_id) h₁).sub
    (base_from_block hq (measurable_const.add measurable_id) h₂)

private theorem base_scale (ha : 1 < α) (hb : α < 2) (hδ : 0 < δ) (v : ℝ) :
    Band.base (α-1) |v| = δ^(α-1)*Band.base (α-1) |δ*v| := by
  have he (x : ℝ) : block (α-1) 0 x = Band.base (α-1) |x| := by
    by_cases hx : x = 0 <;> simp [block,Band.G,Band.base,hx]
  rw [← he,← he,← block_scale ha hb hδ 0,mul_zero]

private def rowSource (q L y : ℝ) (j : ℤ) (z : ℝ) :=
  if j = 0 then 0 else pair q z (y+(j:ℝ)*L)

private theorem source_scale (ha : 1 < α) (hb : α < 2)
    (hδ : 0 < δ) (hper : δ*L = 2*π) (y z : ℝ) (j : ℤ) :
    rowSource (α-1) L y j z = δ^(α-1) *
      (if j = 0 then 0 else zeroTerm (α-1) (δ*(y-z)) (δ*(y+z)) j) := by
  by_cases hj : j = 0
  · simp [rowSource,hj]
  rw [rowSource,ite_eq_right hj,ite_eq_right hj,pair,
    base_scale ha hb hδ (y+j*L-z),base_scale ha hb hδ (y+j*L+z),zeroTerm,
    show δ*(y+j*L-z) = δ*(y-z)+j*(2*π) by rw [← hper]; ring,
    show δ*(y+j*L+z) = δ*(y+z)+j*(2*π) by rw [← hper]; ring,mul_sub (δ^(α-1))]

omit [IsProbabilityMeasure ν] in
private theorem source_nonzero (p : Band.Profile ε ν) (y : ℝ) :
    ∀ᵐ z ∂ν, y-z ≠ 0 ∧ y+z ≠ 0 := by
  have hn (t : ℝ) : ∀ᵐ z ∂ν, z ≠ t := by
    rw [ae_iff]
    change ν {z : ℝ | ¬z ≠ t} = 0
    rw [show {z : ℝ | ¬z ≠ t} = {t} by ext z; simp]
    exact p.null_singleton t
  filter_upwards [hn y,hn (-y)] with z h₁ h₂
  exact ⟨sub_ne_zero.mpr (Ne.symm h₁),fun h => h₂ (eq_neg_of_add_eq_zero_right h)⟩

private theorem source_window (he : ε ≤ 1/4) (hδ : 0 < δ)
    (hδ' : δ ≤ 1/5) (hy : |y| < 7/2) (hz : z ∈ Band.I ε) :
    |δ*(y-z)| ≤ 1 ∧ |δ*(y+z)| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := pair_window he hy hz
  rw [abs_mul,abs_mul,abs_of_pos hδ]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ hδ.le,mul_le_mul_of_nonneg_left h₂ hδ.le]

omit [IsProbabilityMeasure ν] in
private theorem source_norm (ha : 1 < α) (hb : α < 2) (he : ε ≤ 1/4)
    (p : Band.Profile ε ν) (hδ : 0 < δ) (hδ' : δ ≤ 1/5)
    (hper : δ*L = 2*π) (hy : |y| < 7/2) (j : ℤ) :
    ∀ᵐ z ∂ν, ‖rowSource (α-1) L y j z‖ ≤ δ^(α-1)*zeroRowWeight α j := by
  filter_upwards [p.strip,source_nonzero p y] with z hz hn
  obtain ⟨hs,ht⟩ := source_window he hδ hδ' hy hz
  rw [source_scale ha hb hδ hper,norm_mul,Real.norm_of_nonneg (rpow_pos_of_pos hδ _).le]
  apply mul_le_mul_of_nonneg_left _ (rpow_pos_of_pos hδ _).le
  by_cases hj : j = 0
  · rw [ite_eq_left hj,norm_zero]
    exact zeroRowWeight_nonneg ha hb _
  rw [ite_eq_right hj]
  exact zeroTerm_bound ha hb hs ht (mul_ne_zero hδ.ne' hn.1) (mul_ne_zero hδ.ne' hn.2) hj

omit [IsProbabilityMeasure ν] in
private theorem source_sum (ha : 1 < α) (hb : α < 2) (he : ε ≤ 1/4)
    (p : Band.Profile ε ν) (hδ : 0 < δ) (hδ' : δ ≤ 1/5)
    (hper : δ*L = 2*π) (hy : |y| < 7/2) :
    ∀ᵐ z ∂ν, HasSum (fun j => rowSource (α-1) L y j z) (pairK α false δ 0 y z) := by
  filter_upwards [p.strip,source_nonzero p y] with z hz hn
  obtain ⟨hs,ht⟩ := source_window he hδ hδ' hy hz
  have hu := zeroTerm_sum ha hb hs ht (mul_ne_zero hδ.ne' hn.1) (mul_ne_zero hδ.ne' hn.2)
  have ht' := hu.mul_left (δ^(α-1))
  rw [mul_sub (δ^(α-1))] at ht'
  simp only [pairK,zeroKernel,Bool.false_eq_true,ite_false,angularJet,Nat.cast_zero,
    Int.cast_zero,add_zero]
  exact ht'.congr_fun (source_scale ha hb hδ hper y z)

/-- The image expansion holds at every point of the active strip,
including the two density bands. -/
theorem periodicU_hasSum (ha : 1 < α) (hb : α < 2) (he : ε ≤ 1/4)
    (p : Band.Profile ε ν) (hδ : 0 < δ) (hδ' : δ ≤ 1/5)
    (hper : δ*L = 2*π) (hy : |y| < 7/2) :
    HasSum (fun j : ℤ => Band.U ν (α-1) (y+(j:ℝ)*L))
      (Band.U ν (α-1) y + averaged ν α false δ 0 y) := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hi (j : ℤ) : Integrable (rowSource (α-1) L y j) ν := by
    unfold rowSource
    by_cases hj : j = 0
    · simp only [ite_eq_left hj]
      exact integrable_const (0:ℝ)
    simp only [ite_eq_right hj]
    exact U_pair_integrable hq p _
  have hs : Summable (fun j : ℤ => ∫ z, ‖rowSource (α-1) L y j z‖ ∂ν) := by
    refine ((zeroRowWeight_summable ha).mul_left (δ^(α-1))).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) fun j => ?_
    simpa using integral_mono_ae (hi j).norm
      (integrable_const (δ^(α-1)*zeroRowWeight α j)) (source_norm ha hb he p hδ hδ' hper hy j)
  have ht := hasSum_integral_of_summable_integral_norm hi hs
  have heq : (∫ z, ∑' j, rowSource (α-1) L y j z ∂ν) = averaged ν α false δ 0 y :=
    integral_congr_ae ((source_sum ha hb he p hδ hδ' hper hy).mono fun _ h => h.tsum_eq)
  rw [heq] at ht
  refine ((hasSum_ite_eq (0:ℤ) (Band.U ν (α-1) y)).add ht).congr_fun fun j => ?_
  by_cases hj : j = 0
  · simp [hj,rowSource]
  simp only [rowSource,ite_eq_right hj,zero_add]
  rfl

theorem periodicU_eq (ha : 1 < α) (hb : α < 2) (he : ε ≤ 1/4)
    (p : Band.Profile ε ν) (hδ : 0 < δ) (hδ' : δ ≤ 1/5)
    (hper : δ*L = 2*π) (hy : |y| < 7/2) :
    periodicU ν (α-1) L y - Band.U ν (α-1) y = averaged ν α false δ 0 y := by
  rw [periodicU,periodFold,(periodicU_hasSum ha hb he p hδ hδ' hper hy).tsum_eq,add_sub_cancel_left]

end GsqgSingular.Riesz
