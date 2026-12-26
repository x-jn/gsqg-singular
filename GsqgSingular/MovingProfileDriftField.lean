/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileFootprint
public import GsqgSingular.EarlyProfileConcrete
public import GsqgSingular.StripMollify

@[expose] public section

/-!
# The affine and prescribed drift on the terminal interval

The physical speed dominates all affine coefficients on this interval.
The threshold depends on the strain constants. The resulting bound
for the velocity, after division by the speed, has an absolute constant.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open StripTimes PacketBudget TimeChange
open EarlyProfile (affine)
open StripMollify (Slice)

variable {a T α c C P S l H r t f : ℝ} {χ b bstar g v : ℝ → ℝ} {U : Field}

theorem speed_window (h₂ : H2 a T c C P l χ b bstar)
    (h : Late a T α C l (q l) S f g b bstar v H)
    (hc : 0 < c) (hC : 1 ≤ C) (hP : 1 ≤ P) (hl : 1 ≤ l)
    (hQ : 4*C^2/c ≤ q l) (ht : t ∈ Icc a T)
    (hwin : clock T v t ∈ Icc (-S) 0) :
    1 ≤ v t ∧ |χ t| ≤ v t ∧ |bstar t| ≤ v t := by
  have hq := q_pos l
  have hv := h.rescale.pos _ ht
  have hC' := zero_lt_one.trans_le hC
  have hP' := zero_lt_one.trans_le hP
  obtain ⟨hp,hp'⟩ := h₂.strain_range hl hc hC hP ht
  obtain ⟨hb,hb'⟩ := h₂.shear _ ht
  have hn := h.near (clock T v t) ⟨by linarith only [hwin.1,hwin.2],hwin.2⟩
  dsimp only at hn
  rw [h.rescale.left ht] at hn
  have h₀ : c*P*q l ≤ 4*C*v t := by
    have he := hb.trans ((div_le_iff₀ hv).mp hn)
    rw [div_mul_eq_mul_div] at he
    exact (le_div_iff₀ hq).mp he
  have hL := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hQ) hP'.le
  have hs : C*P ≤ v t := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*C)
    linarith only [h₀,hL]
  rw [abs_of_pos hp,abs_of_pos ((mul_pos hc hP').trans_le hb)]
  exact ⟨(one_le_mul_of_one_le_of_one_le hC hP).trans hs,hp'.trans hs,hb'.trans hs⟩

theorem gradient_zone (h : Slice U) {z : Point} (hz : fderiv ℝ U z ≠ 0) :
    |z.2| ∈ Icc (17/20:ℝ) (23/20) := by
  have hc : Continuous (fun x : Point => |x.2|) := continuous_snd.abs
  constructor
  · by_contra! hh
    have he : U =ᶠ[𝓝 z] (fun _ => 1) := by
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hh)] with y hy
      exact h.plateau y hy.le
    exact hz (by rw [he.fderiv_eq]; simp)
  by_contra! hh
  have he : U =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hh)] with y hy
    exact h.vanish y hy.le
  exact hz (by rw [he.fderiv_eq]; simp)

theorem normalized_drift (hv : 1 ≤ v t) (hχ : |χ t| ≤ v t) (hb : |bstar t| ≤ v t)
    (hr : r ∈ Icc 0 1) {w z : Point} (hz : |z.2| ≤ 23/20) (hw : ‖w‖ ≤ r) :
    ‖affine χ bstar t z + w‖ ≤ 4*(1+|z.1|)*v t ∧
    |(affine χ bstar t z + w).2| ≤ 4*r*v t := by
  have hV := zero_le_one.trans hv
  have h₀ : 0 ≤ |z.1| * v t := mul_nonneg (abs_nonneg _) hV
  have h₁ := mul_le_mul_of_nonneg_right hχ (abs_nonneg z.1)
  have h₂ := mul_le_mul hb hz (abs_nonneg _) hV
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [affine,Prod.norm_def,Real.norm_eq_abs,norm_zero,max_eq_left (abs_nonneg _)]
    have h₃ := abs_add_le (2*χ t*z.1) (bstar t*z.2)
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₃
    linarith only [h₀,h₁,h₂,h₃,hw,hr.2,hv]
  change |0+w.2| ≤ _
  rw [zero_add]
  exact ((norm_snd_le w).trans hw).trans (by
    linarith only [le_mul_of_one_le_right hr.1 hv,hr.1])

end GsqgSingular.MovingProfile
end
