/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszMoving

@[expose] public section

/-!
# Lipschitz control with a moving vertical period

This is the continuity estimate for the actual angular integer n.
Differentiation of the image sum is taken with n fixed.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Space Scales Profile Bump density)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {α R ε a k l η v : ℝ} {n : ℕ} {φ : ℝ → ℝ}

theorem moving_shear_deriv (ha : 1 < α) (hu : α < 2) (he : ε ≤ 1/4)
    (p : Profile ε ν) (hk : 0 < k) (hn : 5*k < n) (hv : |v| ≤ 3) :
    HasDerivAt (fun t => shearError ν α (movingLength n t) v)
      (-shearRate ν α (movingLength n k) v / k) k := by
  obtain ⟨hn',_,_,hL,_,_⟩ := movingLength_facts hk hn
  have hh := shearRate_commute ha hu he p hL (by linarith : |v| < 7/2) 0
  simp only [iteratedDeriv_zero] at hh
  have hd := hh.comp k ((hasDerivAt_const k (2*π*n)).div (hasDerivAt_id' k) hk.ne')
  convert! hd using 1
  unfold movingLength
  field_simp
  ring

theorem moving_shear_difference (ha : 1 < α) (hu : α < 2) (he : ε ≤ 1/4)
    (p : Profile ε ν) (h₀ : 0 < a) (hn : 5*R < n)
    (hk : k ∈ Icc a R) (hl : l ∈ Icc a R) (hv : |v| ≤ 3) :
    ‖shearError ν α (movingLength n l) v - shearError ν α (movingLength n k) v‖ ≤
      (20*Cboth α 1 * (R/n)^(α+1)/a)*|l-k| := by
  rw [← Real.norm_eq_abs (l-k)]
  refine (convex_Icc a R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun t => shearError ν α (movingLength n t) v)
    (f':=fun t => -shearRate ν α (movingLength n t) v / t)
    (fun t (ht : t ∈ Icc a R) => (moving_shear_deriv ha hu he p (h₀.trans_le ht.1)
      (by linarith [ht.2] : 5*t < n) hv).hasDerivWithinAt) ?_ hk hl
  intro t ht
  have hpp := h₀.trans_le ht.1
  have hb := moving_shear_bound ha hu he p hpp ht.2 hn hv
  rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos hpp]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) h₀ ht.1).trans
    (div_le_div_of_nonneg_right ((le_add_of_nonneg_left (abs_nonneg _)).trans hb) h₀.le)

theorem moving_replica_difference (ha : 1 < α) (hu : α < 2)
    (h₀ : 0 < a) (hR : 0 < R) (hn : 5*R < n) :
    ∃ C > 0, ∀ {k l v : ℝ}, k ∈ Icc a R → l ∈ Icc a R → |v| ≤ 4 →
      ‖replica α (movingLength n l) l v - replica α (movingLength n k) k v‖ ≤
        C * |l-k| := by
  have hn' : 0 < n := (movingLength_facts hR hn).1
  obtain ⟨C,hC,h⟩ := harmonicError_bound ha hu h₀ 0
  refine ⟨C*exp (-(n:ℝ)/4),by positivity,?_⟩
  intro k l v hk hl hv
  have hd (t : ℝ) (ht : t ∈ Icc a R) :
      HasDerivAt (fun x => replica α (movingLength n x) x v) (harmonicRate α n 1 t v) t := by
    have ht' := h₀.trans_le ht.1
    have hh : |t/n*v| < 1 := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < t/n),div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hv ht'.le,ht.2]
    simpa only [iteratedDeriv_zero,harmonicError,Int.cast_one,abs_one,one_mul,replica,movingLength]
      using harmonicRate_commute ha hu hn' (one_ne_zero : (1:ℤ) ≠ 0) ht' hh 0
  rw [← Real.norm_eq_abs (l-k)]
  refine (convex_Icc a R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun x => replica α (movingLength n x) x v)
    (f':=fun t => harmonicRate α n 1 t v)
    (fun t ht => (hd t ht).hasDerivWithinAt) ?_ hk hl
  intro t ht
  have hb := h hn' (one_ne_zero : (1:ℤ) ≠ 0) ht.1 (by linarith [ht.2]) hv
  simp only [iteratedDeriv_zero, Int.cast_one, abs_one, one_mul] at hb
  rw [Real.norm_eq_abs]
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans hb

def movingExtra (ν : Measure ℝ) (α η : ℝ) (n : ℕ) (k : ℝ) (x : Space ν) :=
  extra (shearError ν α (movingLength n k)) (imageKernel α (movingLength n k) k η) x x

theorem moving_extra_difference (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) (h₀ : 0 < a) (hn : 5*R < n) :
    ∃ C > 0, ∀ {η k l : ℝ}, |η-1| ≤ 1 → k ∈ Icc a R → l ∈ Icc a R →
      ∀ x : Space (density φ),
      |movingExtra (density φ) α η n l x - movingExtra (density φ) α η n k x| ≤
        C * |l-k| * ‖x‖^2 := by
  let _ := p.probability
  obtain ⟨C,hC,h⟩ := moving_replica_difference ha hu h₀ s.Rpos hn
  let D := 20*Cboth α 1 * (R/n)^(α+1)/a
  have hD : 0 < D := by
    have hn' : 0 < n := (movingLength_facts s.Rpos hn).1
    have hc := Cboth_pos ha hu 1
    have hr := s.Rpos
    unfold D
    positivity
  refine ⟨2*(D+2*C),by positivity,?_⟩
  intro η k l hη hk hl x
  have hk' := moving_small ha hu s p (h₀.trans_le hk.1) hk.2 hn hη
  have hl' := moving_small ha hu s p (h₀.trans_le hl.1) hl.2 hn hη
  rw [mul_assoc 2 (D+2*C)]
  apply hl'.subtract hk' (by positivity)
  · filter_upwards [p.profile.strip] with z hz
    have ht := s.point hz
    exact (moving_shear_difference ha hu (by linarith [s.thin]) p.profile h₀ hn hk hl
      (show |z| ≤ 3 from abs_le.mpr ⟨by linarith,by linarith⟩)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (abs_nonneg _))
  · filter_upwards [p.profile.pairs] with w hw
    obtain ⟨h₁,h₂⟩ := imageKernel_window s hw
    rw [imageKernel,imageKernel,add_sub_add_comm,← mul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Real.norm_eq_abs (η-1)]
    have ht := (mul_le_of_le_one_left (norm_nonneg _) hη).trans (h hk hl h₂)
    exact (add_le_add (h hk hl h₁) ht).trans (by linarith only [mul_nonneg hD.le (abs_nonneg (l-k))])

end GsqgSingular.Riesz
