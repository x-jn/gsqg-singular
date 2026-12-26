/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszPencil
public import GsqgSingular.RieszEverywhere
public import GsqgSingular.BandSmoothShear

@[expose] public section

/-!
# The actual periodic correction in the energy space

The simple growing root persists at every fixed interior frequency
when the scaled torus is large enough. The comparison is uniform in
the nonzero horizontal integer. The cutoff in the interior is allowed
to depend on the distance to the endpoints of the instability band.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Bump Profile density kc Klo Scales)

variable {α δ L k ε R q η v : ℝ} {φ : ℝ → ℝ} {n : ℤ}

def replica (α L k v : ℝ) := periodicBlock (α-1) L k v - block (α-1) k v

def imageKernel (α L k η : ℝ) (w : ℝ × ℝ) :=
  replica α L k (Band.a w) + (η-1) * replica α L k (Band.r w)

def imageCost (α L : ℝ) :=
  (20 * Cboth α 1 * (2*π)^(α+1)) * L^(-(α-1)-2) +
    2 * (modeConstant α * (2*π)^(α-1) * L^(-(α-1)))

theorem imageCost_limit (ha : 1 < α) : Tendsto (imageCost α) atTop (𝓝 0) := by
  have h₁ := (tendsto_rpow_neg_atTop (show 0 < α+1 by linarith)).const_mul
    (20 * Cboth α 1 * (2*π)^(α+1))
  have h₂ := (tendsto_rpow_neg_atTop (show 0 < α-1 by linarith)).const_mul
    (modeConstant α * (2*π)^(α-1))
  simpa only [imageCost,show -(α+1) = -(α-1)-2 by ring,mul_zero,add_zero]
    using! h₁.add (h₂.const_mul 2)

theorem periodicBlock_measurable (hq : q ∈ Ioo (0:ℝ) 1) (L k : ℝ) :
    Measurable (periodicBlock q L k) := by
  have hm : Measurable (block q k) := (Band.G_measurable hq _).comp continuous_abs.measurable
  exact Measurable.tsum fun _ => hm.comp (measurable_id.add measurable_const)

theorem imageKernel_measurable (ha : 1 < α) (hu : α < 2) (L k η : ℝ) :
    Measurable (imageKernel α L k η) := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hm : Measurable (replica α L k) :=
    (periodicBlock_measurable hq L k).sub ((Band.G_measurable hq _).comp continuous_abs.measurable)
  unfold imageKernel Band.a Band.r
  fun_prop

theorem replica_eq (ha : 1 < α) (hu : α < 2) (hL : 10*π < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hn : n ≠ 0) (hv : |v| ≤ 4) :
    replica α L (δ*n) v = (modeError α δ (δ*n) v).re := by
  have h₀ : 0 < L := by linarith [pi_pos]
  have hd : δ < 1/5 := (mul_lt_mul_iff_of_pos_right h₀).mp (by linarith)
  have hw : |δ*v| ≤ 1 := by
    rw [abs_mul,abs_of_pos hδ]
    linarith [mul_le_mul_of_nonneg_left hv hδ.le]
  rw [replica,periodicBlock_sharp ha hu hδ hper hn hw]
  simp only [modeError,modeErrorJet,Nat.cast_zero,add_zero,mul_div_cancel_left₀ _ hδ.ne',
    Complex.real_smul,Complex.re_ofReal_mul]

theorem replica_bound (ha : 1 < α) (hu : α < 2) (hL : 10*π < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hn : n ≠ 0) (hv : |v| ≤ 4) :
    |replica α L (δ*n) v| ≤ modeConstant α * (2*π)^(α-1) * L^(-(α-1)) := by
  rw [replica_eq ha hu hL hδ hper hn hv]
  refine (Complex.abs_re_le_norm _).trans ?_
  have h₀ : 0 < L := by linarith [pi_pos]
  simpa only [iteratedDeriv_zero,Nat.cast_zero,sub_zero,pow_zero,Nat.factorial_zero,
    Nat.cast_one,mul_one,show 1-α = -(α-1) by ring] using
    modeError_bound ha hu hδ h₀ hper (δ*n) (v:=v) (by linarith [two_le_pi]) 0

theorem image_small (ha : 1 < α) (hu : α < 2) (hL : 10*π < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hn : n ≠ 0) (s : Scales (α-1) R ε) (p : Bump ε φ)
    (hη : |η-1| ≤ 1) :
    Small (density φ) (shearError (density φ) α L) (imageKernel α L (δ*n) η)
      (imageCost α L) := by
  let _ := p.probability
  have h₀ : 0 < L := by linarith [pi_pos]
  have hc := Cboth_pos ha hu 1
  have hm := modeConstant_pos ha hu
  refine ⟨by unfold imageCost; positivity,?_,imageKernel_measurable ha hu _ _ _,?_,?_,?_⟩
  · have ht := (p.shear_smooth s.exponent).continuous.measurable
    exact (Measurable.tsum fun _ => ht.comp (measurable_id.add measurable_const)).sub ht
  · intro w
    simp only [imageKernel,Band.a,Band.r,Prod.fst_swap,Prod.snd_swap,
      abs_sub_comm w.2 w.1,add_comm w.2 w.1]
  · filter_upwards [p.profile.strip] with z hz
    have he := s.point hz
    have hw := shearError_bound ha hu (by linarith [s.thin]) p.profile hL
      (show |z| ≤ 3 from abs_le.mpr ⟨by linarith,by linarith⟩) 0
    rw [iteratedDeriv_zero] at hw
    rw [imageCost,Real.norm_eq_abs]
    exact ((le_add_of_nonneg_right (abs_nonneg _)).trans hw).trans
      (le_add_of_nonneg_right (by positivity))
  · filter_upwards [p.profile.pairs] with w hw
    obtain ⟨h₁,h₂⟩ := s.point hw.1
    obtain ⟨h₃,h₄⟩ := s.point hw.2
    have ha' : |Band.a w| ≤ 4 := by
      rw [Band.a,abs_abs]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hr : |Band.r w| ≤ 4 := abs_le.mpr ⟨by unfold Band.r; linarith,by unfold Band.r; linarith⟩
    rw [imageCost,Real.norm_eq_abs,imageKernel]
    refine (abs_add_le _ _).trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
    rw [two_mul,abs_mul]
    refine add_le_add (replica_bound ha hu hL hδ hper hn ha') ?_
    exact (mul_le_of_le_one_left (abs_nonneg _) hη).trans
      (replica_bound ha hu hL hδ hper hn hr)

def periodicWeak (ν : Measure ℝ) [IsProbabilityMeasure ν] (α L k : ℝ) :=
  correctedMode ν (α-1) k (shearError ν α L) (imageKernel α L k 0) (imageKernel α L k 2)

theorem periodic_growth (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hk : 0 < k) (hband : k < kc (density φ) (α-1) 0) :
    ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ*L = 2*π → ∀ n : ℤ, δ*n = k →
      SimpleGrowth (density φ) (periodicWeak (density φ) α L k) := by
  have h₀ := Band.Klo_pos s hk (le_refl 0)
  have hm := Band.m_below s p.profile (le_refl 0) hk.le hband
  have ht := (imageCost_limit ha).const_mul 2
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (10*π),ht.eventually (gt_mem_nhds h₀),
    ht.eventually (gt_mem_nhds (Band.d_pos s.exponent)),
    ht.eventually (gt_mem_nhds (neg_pos.mpr hm))] with L hL h₁ h₂ h₃
  intro δ hδ hper n he
  have hn : n ≠ 0 := by rintro rfl; simp [← he] at hk
  refine small_growth s p.profile hk hband ?_ ?_ h₁ h₂ h₃
  · rw [← he]
    exact image_small ha hu hL hδ hper hn s p (by norm_num)
  · rw [← he]
    exact image_small ha hu hL hδ hper hn s p (by norm_num)

end GsqgSingular.Riesz
