/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedLevelPower

@[expose] public section

/-!
# Pointwise velocity growth at the singular point

Local circulation on a square disjoint from the origin turns a
signed vorticity average into an obstruction to a pointwise Lipschitz
bound. The velocity is compared with its own value at the origin.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Real ContDiff NNReal
namespace GsqgSingular.Causal.Observed.EndMap

open Scales StrictPeak StripLimit Terminal

variable {α b P M : ℝ} {A B : ℝ → ℝ} {f z : Field} {χ : Path} {v : Velocity}

theorem odd_zero (o : Outcome α P f χ v z M A B) : v P 0 = 0 := by
  have h := (o.symmetry _ (right_mem_Icc.mpr o.blowup.2.1.le)).2 (0 : Point)
  rw [neg_zero] at h
  ext
  · have h₁ := congrArg Prod.fst h
    simp only [Prod.fst_neg] at h₁
    change (v P 0).1 = 0
    linarith
  have h₂ := congrArg Prod.snd h
  simp only [Prod.snd_neg] at h₂
  change (v P 0).2 = 0
  linarith

theorem samples (hb : 0 < b) (o : Outcome α P f χ v z M A B)
    (hc : Curvature P v) (he : Envelope b P v) (hl : Lower b P v) :
    ∃ K > 0, ∀ᶠ i in atTop, ∃ x ∈ square (tube b i),
      K * H b i * ‖x‖ < dist (v P x) (v P 0) := by
  have hP := o.blowup.2.1
  have hv := o.velocity.2.2.2.2.2.2.1
  obtain ⟨κ,hκ,h⟩ := hl
  obtain ⟨C,hC,D,_,hD⟩ := closed_cost he hP hv
  refine ⟨κ/48,by positivity,?_⟩
  filter_upwards [h,hD,(tube_limit hb).eventually
    (gt_mem_nhds (show 0 < π/6 by positivity))] with i hi hcost hr
  have ht := tube_pos b i
  have hp : 6*tube b i ≤ π := by linarith only [show tube b i < π/6 from hr]
  have hf (x) (hx : x ∈ square (tube b i)) : DifferentiableAt ℝ (v P) x :=
    (hc.at_point hP hv (fun _ ht => (velocity_regular o ht).differentiable one_ne_zero)
      (square_off ht hp hx)).1
  have hi' : IntegrableOn (rotation (v P)) (square (tube b i)) := by
    refine (integrableOn_const (C := 2*control b C D i) (square_compact _).measure_ne_top).mono'
      (Shear.continuous_curl.measurable.comp (measurable_fderiv ℝ (v P))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (square_compact (tube b i)).measurableSet] with x hx
    exact square_bound hC (hcost P (right_mem_Icc.mpr hP.le)) hp hx
  have h0 := odd_zero o
  by_contra! Hx
  have hh (x) (hx : x ∈ square (tube b i)) :
      ‖v P x‖ ≤ κ/48 * H b i * (6*tube b i) := by
    have hy := Hx x hx
    rw [h0,dist_zero_right] at hy
    exact hy.trans (mul_le_mul_of_nonneg_left (square_norm ht hx).2
      (mul_nonneg (by positivity) (H_pos _ _).le))
  have hl' := local_circulation ht (o.velocity.face_continuous hP) hf hi' hh
  linarith only [hi,(abs_le.mp hl').2,mul_pos (mul_pos hκ (H_pos b i)) (sq_pos_of_pos ht)]


/-- The relevant spatial modulus. Only small positive radii are used. -/
def gauge (c r : ℝ) := r * Real.exp (c * (Real.log (-Real.log r))^2)

theorem radius_le_gauge (c r : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ r) : r ≤ gauge c r :=
  le_mul_of_one_le_right hr (Real.one_le_exp (mul_nonneg hc (sq_nonneg _)))

theorem square_gauge {C K : ℝ} (hb : 0 < b) (hC : 0 < C) (hK : 0 < K) :
    ∀ᶠ i in atTop, ∀ x ∈ square (tube b i),
      C * gauge (2500/729) ‖x‖ ≤ K * H b i * ‖x‖ := by
  have h₂ : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ht := (tendsto_log_L hb).const_mul_atTop h₂
  let E := Real.log C - Real.log K + 25/9 * b^2 + 2500/729 * (Real.log 2)^2
  filter_upwards [ht.eventually_ge_atTop (E / (500/81)),(tube_limit hb).eventually
    (gt_mem_nhds (show 0 < Real.exp (-1)/6 by positivity))] with i hi hr
  intro x hx
  have h := square_norm (tube_pos b i) hx
  have ht : tube b i ≤ ‖x‖ := by linarith only [h.1,tube_pos b i]
  have hx' := (tube_pos b i).trans_le ht
  have hx'' : ‖x‖ ≤ Real.exp (-1) := by
    linarith only [h.2,show tube b i < Real.exp (-1) / 6 from hr]
  have hx₀ : 1 ≤ -Real.log ‖x‖ := by
    have hm := Real.log_le_log hx' hx''
    rw [Real.log_exp] at hm
    linarith only [hm]
  have hm : -Real.log ‖x‖ ≤ L b i ^ (9/10:ℝ) / 2 := by
    have hn := Real.log_le_log (tube_pos b i) ht
    rw [tube,Real.log_exp] at hn
    linarith only [hn]
  have hj := Real.log_le_log (zero_lt_one.trans_le hx₀) hm
  rw [Real.log_div (Real.rpow_pos_of_pos (L_pos b i) _).ne' two_ne_zero,
    Real.log_rpow (L_pos b i)] at hj
  have hs := pow_le_pow_left₀ (Real.log_nonneg hx₀) hj 2
  rw [gauge,mul_left_comm,mul_comm ‖x‖,mul_le_mul_iff_left₀ hx',
    ← Real.log_le_log_iff (by positivity) (mul_pos hK (H_pos b i)),
    Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_mul hK.ne' (H_pos b i).ne',
    Real.log_exp,log_H]
  change E / (500/81) ≤ Real.log 2 * Real.log (L b i) at hi
  unfold E at hi
  linarith only [hs,hi]

end GsqgSingular.Causal.Observed.EndMap

namespace GsqgSingular.Causal.Observed.Diagonal

open EndMap

variable {α b P M : ℝ} {A B : ℝ → ℝ} {f z : Field} {χ : Path} {v : Velocity}

theorem History.large_increments (h : History α b P f χ v z M A B) (hb : 0 < b)
    {C : ℝ} (hC : 0 < C) :
    ∃ᶠ x : Point in 𝓝[≠] 0, C * EndMap.gauge (2500/729) ‖x‖ < dist (v P x) (v P 0) := by
  obtain ⟨K,hK,hs⟩ := samples hb h.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1
  rw [Filter.Frequently]
  intro hall
  obtain ⟨r,hr,h'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hall
  obtain ⟨δ,hδ,hδ'⟩ := nhds_basis_closedBall.mem_iff.mp hr
  obtain ⟨i,hsi,hgi,hri⟩ := (hs.and ((square_gauge hb hC hK).and
    ((tube_limit hb).eventually (gt_mem_nhds (show 0 < δ/6 by positivity))))).exists
  obtain ⟨x,hx,hx'⟩ := hsi
  have hn := square_norm (tube_pos b i) hx
  have hx₀ : x ≠ 0 := norm_pos_iff.mp (by linarith only [hn.1,tube_pos b i])
  have hmem : x ∈ closedBall 0 δ := mem_closedBall_zero_iff.mpr (by
    linarith only [hn.2,show tube b i < δ/6 from hri])
  exact h' ⟨hδ' hmem,hx₀⟩ ((hgi x hx).trans_lt hx')

theorem History.not_pointwise_lipschitz (h : History α b P f χ v z M A B) (hb : 0 < b)
    (C : ℝ) : ¬ ∀ᶠ x : Point in 𝓝[≠] 0, dist (v P x) (v P 0) ≤ C * dist x 0 := by
  intro he
  have hC : 0 < |C|+1 := by positivity
  obtain ⟨x,hx,hx'⟩ := ((h.large_increments hb hC).and_eventually he).exists
  rw [dist_zero_right] at hx'
  exact hx.not_ge (hx'.trans (mul_le_mul
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    (radius_le_gauge _ _ (by norm_num) (norm_nonneg _)) (norm_nonneg _) hC.le))

theorem History.not_differentiable (h : History α b P f χ v z M A B) (hb : 0 < b) :
    ¬ DifferentiableAt ℝ (v P) 0 := by
  intro he
  obtain ⟨C,hC⟩ := he.isBigO_sub.bound
  apply h.not_pointwise_lipschitz hb C
  filter_upwards [hC.filter_mono nhdsWithin_le_nhds] with x hx
  rw [dist_eq_norm,dist_eq_norm]
  exact hx

theorem History.lipschitz_obstructions (h : History α b P f χ v z M A B) (hb : 0 < b) :
    (∀ W ∈ 𝓝 (0 : Point), ∀ C : ℝ≥0, ¬ LipschitzOnWith C (v P) W) ∧
    (∀ C : ℝ, ¬ ∀ᶠ x : Point in 𝓝[≠] 0, dist (v P x) (v P 0) ≤ C * dist x 0) ∧
    ¬ DifferentiableAt ℝ (v P) 0 :=
  ⟨h.1.nonlip,h.not_pointwise_lipschitz hb,h.not_differentiable hb⟩

end GsqgSingular.Causal.Observed.Diagonal
