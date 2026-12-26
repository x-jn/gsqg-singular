/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszProfileMoment

@[expose] public section

/-!
# Rank-one subtraction in differentiated periodic rows

A positive derivative of the compactly supported source has zero mean.
We subtract the same constant from both reflected and unreflected rows.
The cost of this subtraction is localized to the fixed upper strip.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology ContDiff
namespace GsqgSingular.Riesz
open Band (Scales Bump density)

variable {α R ε L a k t ρ m X B v M : ℝ} {φ g : ℝ → ℝ}

theorem doubleRow_integrable (hq : α-1 ∈ Ioo (0:ℝ) 1) (hL : 0 < L)
    (hk : k ≠ 0) (ρ t : ℝ) : IntegrableOn (doubleRow α L k ρ t) (segment L) := by
  have hi := period_translate_integrable hq hL hk t
  have hh := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    measurableEmbedding_neg (s:=segment L)).mpr hi
  rw [show Neg.neg ⁻¹' segment L = segment L by ext z; simp [segment,← abs_le]] at hh
  simp only [Function.comp_def,sub_neg_eq_add] at hh
  exact hi.add (hh.const_mul ρ)

theorem doubleRow_mass (ha : 1 < α) (hu : α < 2) (hL : 0 < L)
    (hk : 0 < k) (t : ℝ) :
    (∫ z in segment L, doubleRow α L k 1 t z) = 2 * k^(α-2) := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hi := period_translate_integrable hq hL hk.ne' t
  have hh := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    measurableEmbedding_neg (s:=segment L)).mpr hi
  rw [show Neg.neg ⁻¹' segment L = segment L by ext z; simp [segment,← abs_le]] at hh
  simp only [Function.comp_def,sub_neg_eq_add] at hh
  have he : (∫ z in segment L, periodicBlock (α-1) L k (t-z)) = k^(α-2) :=
    (GraphLevel.integral_flip hL (show Function.Periodic (periodicBlock (α-1) L k) L from
      periodFold_periodic _ _) t).trans (periodicBlock_mass ha hu hL hk)
  simp only [doubleRow,one_mul]
  rw [integral_add hi hh,segment_reflect L (fun z => periodicBlock (α-1) L k (t+z))]
  simp only [← sub_eq_add_neg,he,two_mul]

theorem doubleRow_majorant (hq : α-1 ∈ Ioo (0:ℝ) 1) (hρ : |ρ| ≤ 1)
    {z : ℝ} (hm : m ≤ periodicBlock (α-1) L k (t-z)) :
    |doubleRow α L k ρ t z - m| ≤ doubleRow α L k 1 t z - m := by
  rw [doubleRow,add_sub_right_comm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hm),abs_mul,abs_of_nonneg (periodicBlock_nonneg hq _ _ _),
    doubleRow,add_sub_right_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hρ (periodicBlock_nonneg hq _ _ _))

theorem segment_contains (hL : 10 < L) (he : ε ≤ 1/10) :
    Band.I ε ⊆ segment L := fun _ hz => ⟨by linarith [hz.1],by linarith [hz.2]⟩

theorem strip_cost (hL : 10 < L) (hε : 0 < ε) (he : ε ≤ 1/10)
    (hg : ∀ z ∉ Band.I ε, g z = 0) (hb : ∀ z, |g z| ≤ B) :
    |∫ z in segment L, g z| ≤ 2*ε*B := by
  have hw : (∫ z in Band.I ε, B) = 2*ε*B := by
    rw [Band.I,setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]
    ring
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => hg z (fun h => hz (segment_contains hL he h))),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hg,← hw,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (integrableOn_const (by simp [Band.I]))
  exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z

theorem remainder_cost (s : Scales (α-1) R ε) (hL : 10 < L) (h₀ : 0 < a) (hk : a ≤ k)
    (hρ : |ρ| ≤ 1) (hm : 0 ≤ m) (hB : 0 ≤ B)
    (hc : Continuous g) (hg : ∀ z ∉ Band.I ε, g z = 0) (hb : ∀ z, |g z| ≤ B)
    (t : ℝ) : |∫ z in segment L, (doubleRow α L k ρ t z - m) * g z| ≤
      (2 * a^(α-2) + m * (2*ε)) * B := by
  have ha : 1 < α := by linarith [s.exponent.1]
  have hu : α < 2 := by linarith [s.exponent.2]
  have hk' := h₀.trans_le hk
  have hL' : 0 < L := by linarith
  have hi := doubleRow_integrable s.exponent hL' hk'.ne' ρ t
  have hs := hi.mul_continuousOn hc.continuousOn isCompact_Icc
  have hg' : IntegrableOn g (segment L) := hc.integrableOn_Icc
  simp only [sub_mul]
  rw [integral_sub hs (hg'.const_mul m),integral_const_mul]
  refine (abs_sub _ _).trans (le_trans (b:=2*a^(α-2)*B + m*(2*ε*B)) (add_le_add ?_ ?_)
    (by ring_nf; exact le_rfl))
  · refine le_trans (b:=2*k^(α-2)*B) ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h₀ hk (by linarith))
        (by norm_num)) hB)
    rw [← doubleRow_mass ha hu hL' hk' t,← integral_mul_const,← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le ((doubleRow_integrable s.exponent hL' hk'.ne' 1 t).mul_const B)
    filter_upwards with z
    have hd := doubleRow_majorant s.exponent hρ (periodicBlock_nonneg s.exponent L k (t-z))
    rw [sub_zero,sub_zero] at hd
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul hd (hb z) (abs_nonneg _) ((abs_nonneg _).trans hd)
  · rw [abs_mul,abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left (strip_cost hL s.pos s.thin hg hb) hm

theorem doubleRow_compare (s : Scales (α-1) R ε) (hL : 10 < L)
    (hk : k ∈ Ioc 0 R) (hρ : |ρ| ≤ 1)
    {z : ℝ} (ht : t ∈ Band.I ε) (hz : z ∈ Band.I ε) (hne : t ≠ z) :
    |doubleRow α L k ρ t z - rankCost (α-1)| ≤
      periodicPair α L k 2 (t,z) - rankCost (α-1) := by
  have hg := (line_row_bounds s hk.1 (show k ∈ Icc k R from ⟨le_rfl,hk.2⟩)
    (w:=(t,z)) ⟨ht,hz⟩ hne).1
  have hr : 0 < Band.r (t,z) := zero_lt_one.trans_le (s.geom (w:=(t,z)) ⟨ht,hz⟩).2.2.1
  have hm : rankCost (α-1) ≤ periodicBlock (α-1) L k (t-z) := by
    apply le_trans _ (periodicBlock_dom s.exponent hL hk.1 (t-z))
    change _ ≤ Band.G (α-1) k (Band.a (t,z))
    unfold Band.kernel at hg
    unfold rankCost
    linarith only [hg,Band.d_pos s.exponent,Band.G_nonneg s.exponent k hr]
  refine (doubleRow_majorant s.exponent hρ hm).trans_eq ?_
  have he : periodicBlock (α-1) L k |t-z| = periodicBlock (α-1) L k (t-z) := by
    rcases le_total 0 (t-z) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,periodicBlock_even]
  simp only [doubleRow,periodicPair,Band.a,Band.r,he]
  ring

theorem principal_cost [IsProbabilityMeasure (density φ)] (s : Scales (α-1) R ε)
    (p : Bump ε φ) (hL : 10 < L) (hk : k ∈ Ioc 0 R) (hρ : |ρ| ≤ 1)
    (_hX : 0 ≤ X) (hb : ∀ z ∈ Band.I ε, |g z| ≤ X)
    (hr : RowGap (density φ) α L k 2 (rankCost (α-1)) v M) :
    ∀ᵐ t ∂density φ,
      |∫ z in segment L, (doubleRow α L k ρ t z - rankCost (α-1)) * (φ z^2*g z)| ≤
        (periodicU (density φ) (α-1) L t - v) * X := by
  filter_upwards [hr,p.profile.strip,Measure.ae_ae_of_ae_prod p.profile.separated] with t h ht hd
  have he : (∫ z in segment L, (doubleRow α L k ρ t z - rankCost (α-1)) * (φ z^2*g z)) =
      ∫ z, (doubleRow α L k ρ t z - rankCost (α-1)) * g z ∂density φ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,density,
      integral_withDensity_eq_integral_toReal_smul₀ p.integrable.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
      ring
    intro z hz
    simp [upper_support p (fun hu => hz (segment_contains hL s.thin hu))]
  rw [he,← rowOffset_integral s p.profile,← integral_mul_const,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((rowOffset_integrable s p.profile L t v).mul_const X)
  filter_upwards [h,p.profile.strip,hd] with z hz hz' hd'
  have hh := doubleRow_compare s hL hk hρ ht hz' hd'
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (hh.trans (by unfold rowOffset; linarith only [hz.2.1])) (hb z hz')
    (abs_nonneg _) (by unfold rowOffset; linarith only [hz.2.1,hz.1])

end GsqgSingular.Riesz
