/- Jianuo Xu, CC BY 4.0. -/
module
public import GsqgSingular.GlobalEnergyDynamics
public import GsqgSingular.GlobalEnergyTime
public import GsqgSingular.GlobalEnergyEmbedding

@[expose] public section

/-!
# Continuous comparison on a complete slab

The estimate is assumed to be perturbative only up to unit error.
A first-contact argument proves that this restriction holds as a
consequence of the numerical budget. The residual enters linearly.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Real Topology ContDiff
namespace GsqgSingular.GlobalEnergy
open LocalComparison UniformDecay

variable {S t κ : ℝ} {d b F : ℝ → ℝ}

theorem integrable_slab (hS : 0 ≤ S) (hb : ContinuousOn b (Icc 0 S)) :
    IntervalIntegrable b volume 0 S := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hS]
  exact hb

private theorem primitive_const (κ t : ℝ) :
    primitive (fun _ => κ) t = κ * t := by simp [primitive, mul_comm]

/-- An integrating factor followed by a first-contact argument. -/
theorem bootstrap (hκ : 0 ≤ κ)
    (hF : ContinuousOn F (Icc 0 S)) (hb : ContinuousOn b (Icc 0 S))
    (hn : ∀ r ∈ Icc 0 S, 0 ≤ F r) (hbn : ∀ r ∈ Icc 0 S, 0 ≤ b r)
    (hd : ∀ r ∈ Ioo 0 S, √(F r) ≤ 1 →
      ∃ D, HasDerivAt F D r ∧ D ≤ 2 * κ * F r + 2 * b r * √(F r))
    (hsmall : (√(F 0) + ∫ r in (0 : ℝ)..S, b r) * Real.exp (κ * S) < 1)
    (ht : t ∈ Icc 0 S) :
    √(F t) ≤ (√(F 0) + ∫ r in (0 : ℝ)..S, b r) * Real.exp (κ * S) := by
  have hS := ht.1.trans ht.2
  have hc (u : ℝ) (hu : u ∈ Icc 0 S) (h : ∀ r ∈ Ioo 0 u, √(F r) ≤ 1) :
      √(F u) ≤ (√(F 0) + ∫ r in (0 : ℝ)..S, b r) * Real.exp (κ * S) := by
    have hi : Icc 0 u ⊆ Icc 0 S := fun _ hr => ⟨hr.1, hr.2.trans hu.2⟩
    have ho : Ioo 0 u ⊆ Ioo 0 S := fun _ hr => ⟨hr.1, hr.2.trans_le hu.2⟩
    have hx := sqrt_gronwall hu.1 (hF.mono hi) (c := fun _ => κ) continuousOn_const
      (hb.mono hi) (fun x hr => hn x (hi hr)) (fun _ _ => hκ)
      (fun x hr => hbn x (hi (Ioo_subset_Icc_self hr)))
      (fun x hr => hd x (ho hr) (h x hr))
    simp only [primitive_const] at hx
    have hm : ContinuousOn (fun r => b r * Real.exp (-(κ * r))) (Icc 0 u) :=
      (hb.mono hi).mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul continuousOn_id).neg)
    have hi₁ := intervalIntegral.integral_mono_on hu.1 (integrable_slab hu.1 hm)
      (integrable_slab hu.1 (hb.mono hi)) (fun x hr =>
        mul_le_of_le_one_right (hbn x (hi hr)) (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg hκ hr.1))))
    have hi₂ := intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2 (f := b)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hr
        exact hbn x (Ioc_subset_Icc_self hr)) (integrable_slab hS hb)
    exact hx.trans (mul_le_mul (add_le_add le_rfl (hi₁.trans hi₂))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hκ)) (Real.exp_pos _).le
      (add_nonneg (Real.sqrt_nonneg _) (intervalIntegral.integral_nonneg hS hbn)))
  apply hc t ht
  intro r hr
  by_contra! hgt
  let Y := {x ∈ Icc 0 S | 1 ≤ √(F x)}
  have hy : IsClosed Y := isClosed_Icc.isClosed_le continuousOn_const hF.sqrt
  have hy' : IsCompact Y := isCompact_Icc.of_isClosed_subset hy (fun _ hx => hx.1)
  obtain ⟨u,hu⟩ := hy'.exists_isLeast ⟨r, ⟨hr.1.le, hr.2.le.trans ht.2⟩, hgt.le⟩
  have hs := hc u hu.1.1 (by
    intro x hx
    exact le_of_not_ge fun he => (not_le_of_gt hx.2)
      (hu.2 (show x ∈ Y from ⟨⟨hx.1.le, hx.2.le.trans hu.1.1.2⟩, he⟩)))
  exact (not_lt_of_ge hu.1.2) (hs.trans_lt hsmall)


variable {e G r : Path} {C H B : ℝ} {ν : ℝ → ℝ}
    {U K : ℝ → Family} {v : ℝ → Components}

/-- Scale-covariant slope estimate with no restriction on the size of
the error. It is quadratic in the norm for small errors and cubic
for large ones, plus a residual term. -/
theorem slope (hC : 0 ≤ C) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (he : Regular S e) (ht : t ∈ Ioo 0 S) {s : ℝ}
    (hd : HasDerivAt d s t) (hδ : 0 < d t) (hu : d t ≤ 1) (hν : 0 ≤ ν t)
    (hG : SmoothPeriodic (G t)) (hr : SmoothPeriodic (r t))
    (hU : ∀ i, Operator (d t) C (U t i)) (hK : ∀ i, Operator (d t) C (K t i))
    (hv : ∀ i, SmoothPeriodic (v t i)) (hm : ∀ i, Margin (d t) (v t i) (e t) H)
    (hb : SupBound (d t) 7 (G t) B)
    (hdiv : FourierDeriv.divergence
      (physical (d t) (velocity (ν t) (U t) (v t) (e t) (G t))) = 0)
    (heq : ErrorEquation (d t) (ν t) (K t) (velocity (ν t) (U t) (v t) (e t) (G t))
      (e t) (G t) (time S e t) (r t)) :
    ∃ D, HasDerivAt (fun t => energy (d t) (e t)) D t ∧
      D ≤ 2 * (growth (ν t) C H (16 * size (d t) (e t)) B + 5 * |s / d t|) *
        energy (d t) (e t) + 2 * size (d t) (r t) * size (d t) (e t) := by
  have ht' := Ioo_subset_Icc_self ht
  have hs := spatial_le hδ hν hC hH (mul_nonneg (by norm_num) (size_nonneg _ _)) hB
    hU hK (he.slice ht') hG (he.time_reg.slice ht') hr hv hm
    (embedding (he.slice ht') hδ hu) hb hdiv heq
  obtain ⟨D,hD,h₁⟩ := energy_slope he ht hd hδ
  exact ⟨D,hD,by linarith only [hs,h₁]⟩

/-- One common interval of classical transport and residual comparison.
The exterior bound is confined to the closed support of e. Both
operator estimates and the derivative margin are instantaneous. -/
theorem comparison (hC : 0 ≤ C) (hH : 0 ≤ H) (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (he : Regular S e) (hd : ContinuousOn d (Icc 0 S)) (hδ : ∀ t ∈ Icc 0 S, 0 < d t)
    (hu : ∀ t ∈ Ioo 0 S, d t ≤ 1) (hν : ∀ t ∈ Ioo 0 S, 0 ≤ ν t)
    (hrc : ContinuousOn (fun t => size (d t) (r t)) (Icc 0 S))
    (hG : ∀ t ∈ Ioo 0 S, SmoothPeriodic (G t)) (hr : ∀ t ∈ Ioo 0 S, SmoothPeriodic (r t))
    (hU : ∀ t ∈ Ioo 0 S, ∀ i, Operator (d t) C (U t i))
    (hK : ∀ t ∈ Ioo 0 S, ∀ i, Operator (d t) C (K t i))
    (hv : ∀ t ∈ Ioo 0 S, ∀ i, SmoothPeriodic (v t i))
    (hm : ∀ t ∈ Ioo 0 S, ∀ i, Margin (d t) (v t i) (e t) H)
    (hb : ∀ t ∈ Ioo 0 S, SupBound (d t) 7 (G t) B)
    (hdiv : ∀ t ∈ Ioo 0 S, FourierDeriv.divergence
      (physical (d t) (velocity (ν t) (U t) (v t) (e t) (G t))) = 0)
    (heq : ∀ t ∈ Ioo 0 S, ErrorEquation (d t) (ν t) (K t)
      (velocity (ν t) (U t) (v t) (e t) (G t)) (e t) (G t) (time S e t) (r t))
    (hg : ∀ t ∈ Ioo 0 S, ∃ s, HasDerivAt d s t ∧
      growth (ν t) C H 16 B + 5 * |s / d t| ≤ κ)
    (hsmall : (size (d 0) (e 0) + ∫ t in (0 : ℝ)..S, size (d t) (r t)) *
      Real.exp (κ * S) < 1) (ht : t ∈ Icc 0 S) :
    size (d t) (e t) ≤ (size (d 0) (e 0) +
      ∫ t in (0 : ℝ)..S, size (d t) (r t)) * Real.exp (κ * S) := by
  refine bootstrap (F := fun x => energy (d x) (e x)) (b := fun x => size (d x) (r x))
    hκ (energy_continuous he hd hδ) hrc (fun x _ => energy_nonneg (d x) (e x))
    (fun _ _ => size_nonneg _ _) ?_ hsmall ht
  intro u hu' hs
  obtain ⟨s,hd',hg'⟩ := hg u hu'
  obtain ⟨D,hD,hD'⟩ := slope hC hH hB he hu' hd' (hδ u (Ioo_subset_Icc_self hu'))
    (hu u hu') (hν u hu') (hG u hu') (hr u hu') (hU u hu') (hK u hu')
    (hv u hu') (hm u hu') (hb u hu') (hdiv u hu') (heq u hu')
  refine ⟨D,hD,hD'.trans (add_le_add ?_ le_rfl)⟩
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg _ _)
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply le_trans _ hg'
  have hs' : 16 * size (d u) (e u) ≤ 16 := mul_le_of_le_one_right (by norm_num) hs
  unfold growth
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hs' le_rfl)
        (mul_nonneg (hν u hu') hC))) (by norm_num)) (Nat.cast_nonneg _)) le_rfl

end GsqgSingular.GlobalEnergy
