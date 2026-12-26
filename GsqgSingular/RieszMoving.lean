/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszReplica
public import GsqgSingular.RieszVariation

@[expose] public section

/-!
# The image corrections when the frequency and period vary together

The horizontal integer n stays fixed. The physical scale is k/n and
the large period is 2π n/k. Both the error and its Lipschitz constant
in k tend to zero on every fixed compact subinterval of (0,∞).
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Space Scales Profile Bump density)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {α R ε a k l η v : ℝ} {n : ℕ} {φ : ℝ → ℝ}

def movingLength (n : ℕ) (k : ℝ) := 2*π*n/k

def movingPrice (α R : ℝ) (n : ℕ) :=
  20*Cboth α 1 * (R/n)^(α+1) + 2 * (angularConstant α 0 * exp (-(n:ℝ)/4))

theorem movingLength_facts (hk : 0 < k) (hn : 5*k < n) :
    0 < n ∧ 0 < k/n ∧ k/n < 1/5 ∧ 10*π < movingLength n k ∧
      k/n*movingLength n k = 2*π ∧ k/n*((n:ℤ):ℝ) = k := by
  have hn' : (0:ℝ) < n := by linarith
  refine ⟨by exact_mod_cast hn',by positivity,(div_lt_iff₀ hn').mpr (by linarith),?_,?_,?_⟩
  · rw [movingLength,lt_div_iff₀ hk]
    linarith only [mul_lt_mul_of_pos_left hn pi_pos]
  · unfold movingLength
    field_simp
  · rw [Int.cast_natCast,div_mul_cancel₀ _ hn'.ne']

theorem movingPrice_limit (ha : 1 < α) (R : ℝ) :
    Tendsto (movingPrice α R) atTop (𝓝 0) := by
  have h₀ := tendsto_natCast_atTop_atTop (R:=ℝ)
  have h₁ : Tendsto (fun n : ℕ => R/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h₀
  have h₂ := h₁.rpow_const (p:=α+1) (Or.inr (by linarith))
  have he := tendsto_exp_neg_atTop_nhds_zero.comp (h₀.atTop_div_const (by norm_num : (0:ℝ)<4))
  rw [zero_rpow (by linarith : α+1 ≠ 0)] at h₂
  unfold movingPrice
  simpa only [Function.comp_def,neg_div,mul_zero,add_zero]
    using! (h₂.const_mul (20*Cboth α 1)).add ((he.const_mul (angularConstant α 0)).const_mul 2)

theorem moving_shear_bound (ha : 1 < α) (hu : α < 2) (he : ε ≤ 1/4)
    (p : Profile ε ν) (hk : 0 < k) (hR : k ≤ R) (hn : 5*R < n) (hv : |v| ≤ 3) :
    |shearError ν α (movingLength n k) v| + |shearRate ν α (movingLength n k) v| ≤
      20*Cboth α 1 * (R/n)^(α+1) := by
  obtain ⟨hn',hδ,_,hL,hper,_⟩ := movingLength_facts hk (by linarith : 5*k < n)
  have h₀ : 0 < movingLength n k := by linarith [pi_pos]
  have ht := shearError_bound ha hu he p hL hv 0
  rw [iteratedDeriv_zero,iteratedDeriv_zero,Nat.zero_add] at ht
  have hc := Cboth_pos ha hu 1
  refine ht.trans (le_trans (b:=20*Cboth α 1 * (k/n)^(α+1)) (le_of_eq ?_) ?_)
  · rw [show -(α-1)-2 = -(α+1) by ring,(eq_div_iff h₀.ne').mpr hper,
      div_rpow two_pi_pos.le h₀.le,rpow_neg h₀.le,div_eq_mul_inv,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow hδ.le (div_le_div_of_nonneg_right hR (by positivity)) (by linarith))
    (by positivity)

theorem moving_replica_bound (ha : 1 < α) (hu : α < 2) (hk : 0 < k)
    (hn : 5*k < n) (hv : |v| ≤ 4) :
    |replica α (movingLength n k) k v| ≤ angularConstant α 0 * exp (-(n:ℝ)/4) := by
  have ht := harmonicError_exp ha hu (n:=n) (by have := (movingLength_facts hk hn).1; assumption)
    (by norm_num : (1 : ℤ) ≠ 0) hk (by linarith) hv 0
  simpa only [iteratedDeriv_zero,harmonicError,Int.cast_one,abs_one,one_mul,replica,movingLength]
    using ht

theorem imageKernel_window (s : Scales (α-1) R ε) {w : ℝ × ℝ}
    (hw : w.1 ∈ Band.I ε ∧ w.2 ∈ Band.I ε) : |Band.a w| ≤ 4 ∧ |Band.r w| ≤ 4 := by
  obtain ⟨h₁,h₂⟩ := s.point hw.1
  obtain ⟨h₃,h₄⟩ := s.point hw.2
  rw [Band.a,abs_abs,Band.r]
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem moving_small (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε) (p : Bump ε φ)
    (hk : 0 < k) (hR : k ≤ R) (hn : 5*R < n) (hη : |η-1| ≤ 1) :
    Small (density φ) (shearError (density φ) α (movingLength n k))
      (imageKernel α (movingLength n k) k η) (movingPrice α R n) := by
  let _ := p.probability
  obtain ⟨hn',hδ,hd,hL,hper,hk'⟩ := movingLength_facts hk (by linarith : 5*k < n)
  have H := image_small ha hu hL hδ hper (by positivity : (n:ℤ) ≠ 0) s p hη
  rw [hk'] at H
  have hc := Cboth_pos ha hu 1
  have hm := angularConstant_pos ha hu 0
  have hR' := hk.trans_le hR
  refine ⟨by unfold movingPrice; positivity,H.diagonal,H.kernel,H.symmetric,?_,?_⟩
  · filter_upwards [p.profile.strip] with z hz
    have h := s.point hz
    have ht := moving_shear_bound ha hu (by linarith [s.thin]) p.profile hk hR hn
      (show |z| ≤ 3 from abs_le.mpr ⟨by linarith,by linarith⟩)
    rw [movingPrice,Real.norm_eq_abs]
    exact ((le_add_of_nonneg_right (abs_nonneg _)).trans ht).trans
      (le_add_of_nonneg_right (by positivity))
  · filter_upwards [p.profile.pairs] with w hw
    obtain ⟨h₁,h₂⟩ := imageKernel_window s hw
    have ht {v : ℝ} (hv : |v| ≤ 4) := moving_replica_bound ha hu hk (by linarith : 5*k < n) hv
    rw [movingPrice,Real.norm_eq_abs,imageKernel]
    refine (abs_add_le _ _).trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
    rw [two_mul,abs_mul]
    exact add_le_add (ht h₁) ((mul_le_of_le_one_left (abs_nonneg _) hη).trans (ht h₂))

end GsqgSingular.Riesz
