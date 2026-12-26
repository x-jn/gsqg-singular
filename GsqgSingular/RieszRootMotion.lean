/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRootWidth

@[expose] public section

/-!
# Vanishing Lipschitz constants for the moving image forms
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Scales Bump Space density)

variable {α a R ε η : ℝ} {φ : ℝ → ℝ}

def SlowMotion (ν : Measure ℝ) (α a R η : ℝ) (n : ℕ) : Prop :=
  ∀ {r k l : ℝ}, |r-1| ≤ 1 → k ∈ Icc a R → l ∈ Icc a R →
    ∀ x : Space ν, |movingExtra ν α r n l x-movingExtra ν α r n k x| ≤ η*|l-k| * ‖x‖^2

theorem slow_replica (ha : 1 < α) (hu : α < 2) (ha' : 0 < a)
    (hR : 0 < R) (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {k l v : ℝ}, k ∈ Icc a R → l ∈ Icc a R → |v| ≤ 4 →
      ‖replica α (movingLength n l) l v - replica α (movingLength n k) k v‖ ≤
        η * |l-k| := by
  obtain ⟨C,hC,h⟩ := harmonicError_bound ha hu ha' 0
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hd := tendsto_exp_neg_atTop_nhds_zero.comp (ht.atTop_div_const (by norm_num : (0:ℝ)<4))
  have hl := hd.const_mul C
  rw [mul_zero] at hl
  filter_upwards [ht.eventually (eventually_gt_atTop (5*R)),
    hl.eventually (gt_mem_nhds he)] with n hn h₁
  have hn' : 0 < n := (movingLength_facts hR hn).1
  intro k l v hk hl hv
  have h₂ (t : ℝ) (ht : t ∈ Icc a R) :
      HasDerivAt (fun x => replica α (movingLength n x) x v) (harmonicRate α n 1 t v) t := by
    have ht' := ha'.trans_le ht.1
    have hh : |t/n*v| < 1 := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < t/n),div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hv ht'.le,ht.2]
    simpa only [iteratedDeriv_zero,harmonicError,Int.cast_one,abs_one,one_mul,replica,movingLength]
      using harmonicRate_commute ha hu hn' (one_ne_zero : (1:ℤ) ≠ 0) ht' hh 0
  rw [← Real.norm_eq_abs (l-k)]
  refine (convex_Icc a R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun x => replica α (movingLength n x) x v)
    (f':=fun t => harmonicRate α n 1 t v)
    (fun t ht => (h₂ t ht).hasDerivWithinAt) ?_ hk hl
  intro t ht
  have hb := h hn' (one_ne_zero : (1:ℤ) ≠ 0) ht.1 (by linarith [ht.2]) hv
  simp only [iteratedDeriv_zero,Int.cast_one,abs_one,one_mul] at hb
  rw [Real.norm_eq_abs]
  refine ((le_add_of_nonneg_left (abs_nonneg _)).trans hb).trans ?_
  rw [neg_div]
  exact le_of_lt h₁

theorem slow_motion (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε) (p : Bump ε φ)
    (ha' : 0 < a) (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, SlowMotion (density φ) α a R η n := by
  let _ := p.probability
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hd : Tendsto (fun n : ℕ => R/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hs := ((hd.rpow_const (p:=α+1) (Or.inr (by linarith))).const_mul
    (20*Cboth α 1)).div_const a
  rw [Real.zero_rpow (by linarith : α+1 ≠ 0),mul_zero,zero_div] at hs
  filter_upwards [slow_replica ha hu ha' s.Rpos (show 0 < η/4 by positivity),
    ht.eventually (eventually_gt_atTop (5*R)),hs.eventually (gt_mem_nhds (half_pos he))]
    with n h hn hsmall
  intro r k l hr hk hl x
  have hk' := moving_small ha hu s p (ha'.trans_le hk.1) hk.2 hn hr
  have hl' := moving_small ha hu s p (ha'.trans_le hl.1) hl.2 hn hr
  rw [show η*|l-k| = 2*(η/2*|l-k|) by ring]
  apply hl'.subtract hk' (by positivity)
  · filter_upwards [p.profile.strip] with z hz
    have ht' := s.point hz
    exact (moving_shear_difference ha hu (by linarith [s.thin]) p.profile ha' hn hk hl
      (show |z| ≤ 3 from abs_le.mpr ⟨by linarith,by linarith⟩)).trans
      (mul_le_mul_of_nonneg_right (le_of_lt hsmall) (abs_nonneg _))
  filter_upwards [p.profile.pairs] with w hw
  obtain ⟨h₁,h₂⟩ := imageKernel_window s hw
  rw [imageKernel,imageKernel,add_sub_add_comm,← mul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Real.norm_eq_abs (r-1)]
  have ht' := (mul_le_of_le_one_left (norm_nonneg _) hr).trans (h hk hl h₂)
  exact (add_le_add (h hk hl h₁) ht').trans_eq (by ring)

end GsqgSingular.Riesz
