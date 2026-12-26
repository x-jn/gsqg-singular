/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedSharpUpper
public import GsqgSingular.CausalObservedSharpLower
public import GsqgSingular.ScalesOrder

@[expose] public section

/-!
# Exact logarithmic order at the peak
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.Causal.Observed.EndMap.Sharp

open Scales Terminal LayerScale SmoothStability SmoothLimit StripLimit

variable {α b first c C c' C' r R A D t P : ℝ} {g : Rows} {q : Profile}
  {u : ℕ → Velocity} {θ : ℕ → Path} {f : ℕ → Smooth}
  {p : Smooth} {χ : Path} {v : Velocity} {φ : ℕ → ℕ} {i j n : ℕ}

open StrictPeak

def ratio (w : Point → Point) (x : Point) : ℝ :=
  Real.log (1 + dist (w x) (w 0) / ‖x‖) / (Real.log (-Real.log ‖x‖))^2

def Order (P : ℝ) (v : Velocity) : Prop :=
  limsup (ratio (v P)) (𝓝[≠] (0:Point)) = (25/12:ℝ)^2 ∧
    ∀ d > (25/12:ℝ)^2, ∀ᶠ x : Point in 𝓝[≠] 0, ∀ t ∈ Icc 0 P, ratio (v t) x ≤ d

theorem single (hb : 0 < b) (hc : 0 < c) (hD : 0 < D) :
    Tendsto (fun i => Real.log (D*H b (i+1)) / (Real.log (c*L b i))^2)
      atTop (𝓝 ((25/12:ℝ)^2)) := by
  have ht := tendsto_log_L hb
  have hl : Tendsto (fun i => Real.log c / Real.log (L b i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hh : Tendsto (fun i => (Real.log D - 25/9*b^2) / (Real.log (L b i))^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp ht)
  have h := ((tendsto_const_nhds (x := (25/12:ℝ)^2)).add hh).div
    (((tendsto_const_nhds (x := (1:ℝ))).add hl).pow 2) (by norm_num)
  rw [add_zero,add_zero,one_pow,div_one] at h
  refine h.congr fun i => ?_
  have hp := log_L_pos hb i
  have he₀ : Real.log (D*H b (i+1)) / (Real.log (L b i))^2 =
      (25/12:ℝ)^2 + (Real.log D - 25/9*b^2) / (Real.log (L b i))^2 := by
    rw [Real.log_mul hD.ne' (H_pos _ _).ne',log_H,log_L_succ]
    field_simp
    ring
  have he₁ : Real.log (c*L b i) / Real.log (L b i) = 1 + Real.log c / Real.log (L b i) := by
    rw [Real.log_mul hc.ne' (L_pos _ _).ne',add_comm,add_div,div_self hp.ne']
  change ((25/12:ℝ)^2 + (Real.log D - 25/9*b^2) / (Real.log (L b i))^2) /
    (1 + Real.log c / Real.log (L b i))^2 = _
  rw [← he₀,← he₁,div_pow,div_div_div_cancel_right₀ (sq_pos_of_pos hp).ne']

theorem Upper.uniform (h : Upper b P v) (hb : 0 < b) {d : ℝ} (hd : (25/12:ℝ)^2 < d) :
    ∀ᶠ x : Point in 𝓝[≠] 0, ∀ t ∈ Icc 0 P, ratio (v t) x ≤ d := by
  obtain ⟨c,hc,D,hD,h⟩ := h
  obtain ⟨k,hk⟩ := eventually_atTop.mp (((single hb hc hD).eventually (gt_mem_nhds hd)).and
    (((tendsto_L hb).const_mul_atTop hc).eventually (eventually_gt_atTop 1)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0:Point) (core_pos b c k))] with x hx hx'
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx₀ : ‖x‖ < coreRadius b c k := mem_ball_zero_iff.mp hx'
  obtain ⟨i,hi,hl,hu⟩ := window_crossing (core_limit hb hc) hn hx₀
  obtain ⟨h₁,h₂⟩ := hk i hi
  have h₂' := Real.log_pos (show 1 < c * L b i from h₂)
  have hu' := Real.log_le_log hn hu
  rw [coreRadius,Real.log_exp] at hu'
  have hs := Real.log_le_log (mul_pos hc (L_pos b i))
    (show c * L b i ≤ -Real.log ‖x‖ by linarith only [hu'])
  intro t ht
  have hlog := Real.log_le_log (show 0 < 1 + dist (v t x) (v t 0) / ‖x‖ by positivity)
    (h (i+1) t ht x hl)
  rw [ratio,div_le_iff₀ (sq_pos_of_pos (h₂'.trans_le hs))]
  exact hlog.trans (((div_lt_iff₀ (sq_pos_of_pos h₂')).mp h₁).le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂'.le hs 2) ((sq_nonneg _).trans hd.le)))

variable {M : ℝ} {B F : ℝ → ℝ} {f₀ z : Field}

theorem Lower.order_le (h : Lower b P v) (hb : 0 < b)
    (o : Outcome α P f₀ χ v z M B F) (hc : Curvature P v) (he : Envelope b P v)
    {d : ℝ} (hd : ∀ᶠ x : Point in 𝓝[≠] 0, ratio (v P) x ≤ d) :
    (25/12:ℝ)^2 ≤ d := by
  obtain ⟨C,hC,K,hK,h⟩ := samples hb o hc he h
  obtain ⟨r,hr,h'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hd
  obtain ⟨δ,hδ,hδ'⟩ := nhds_basis_closedBall.mem_iff.mp hr
  refine le_of_tendsto (single hb hC hK) ?_
  filter_upwards [h,(core_limit hb hC).eventually (gt_mem_nhds (show 0 < δ/6 by positivity)),
    (core_limit hb hC).eventually (gt_mem_nhds (show 0 < Real.exp (-1)/6 by positivity))]
    with i hi hδi hsmall
  obtain ⟨x,hx,hx'⟩ := hi
  have hn := square_norm (core_pos b C i) hx
  have hx₀ : 0 < ‖x‖ := by linarith only [hn.1,core_pos b C i]
  have hmem : x ∈ closedBall 0 δ := mem_closedBall_zero_iff.mpr (by
    linarith only [hn.2,show coreRadius b C i < δ/6 from hδi])
  have hd' : ratio (v P) x ≤ d := h' ⟨hδ' hmem,norm_pos_iff.mp hx₀⟩

  have hx₁ := Real.log_lt_log hx₀ (show ‖x‖ < Real.exp (-1) by
    linarith only [hn.2,show coreRadius b C i < Real.exp (-1)/6 from hsmall])
  rw [Real.log_exp] at hx₁
  have hl := Real.log_pos (show 1 < -Real.log ‖x‖ by linarith only [hx₁])
  have hx₂ := Real.log_le_log (core_pos b C i)
    (show coreRadius b C i ≤ ‖x‖ by linarith only [hn.1,core_pos b C i])
  rw [coreRadius,Real.log_exp] at hx₂
  have hu := Real.log_le_log (show 0 < -Real.log ‖x‖ by linarith only [hx₁])
    (show -Real.log ‖x‖ ≤ C*L b i by linarith only [hx₂])
  have hx₃ : K*H b (i+1) ≤ 1 + dist (v P x) (v P 0) / ‖x‖ :=
    ((lt_div_iff₀ hx₀).mpr hx').le.trans (le_add_of_nonneg_left zero_le_one)
  refine le_trans ?_ hd'
  exact div_le_div₀ (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg dist_nonneg hx₀.le)))
    (Real.log_le_log (mul_pos hK (H_pos _ _)) hx₃)
    (sq_pos_of_pos hl) (pow_le_pow_left₀ hl.le hu 2)

theorem order (hb : 0 < b) (o : Outcome α P f₀ χ v z M B F)
    (hc : Curvature P v) (he : Envelope b P v)
    (hu : Upper b P v) (hl : Lower b P v) : Order P v := by
  refine ⟨?_,fun _ hd => hu.uniform hb hd⟩
  let S := {d : ℝ | ∀ᶠ x : Point in 𝓝[≠] 0, ratio (v P) x ≤ d}
  have h₁ : ∀ d > (25/12:ℝ)^2, d ∈ S := fun _ hd =>
    (hu.uniform hb hd).mono fun _ hx => hx P (right_mem_Icc.mpr o.blowup.2.1.le)
  have h₂ : ∀ d ∈ S, (25/12:ℝ)^2 ≤ d := fun _ hd => hl.order_le hb o hc he hd
  rw [limsup_eq]
  refine le_antisymm ?_ (le_csInf (show S.Nonempty from ⟨5,h₁ 5 (by norm_num)⟩) h₂)
  change sInf S ≤ _
  by_contra! hbad
  obtain ⟨d,hd,hd'⟩ := exists_between hbad
  exact (not_lt_of_ge (csInf_le (show BddBelow S from ⟨_,h₂⟩) (h₁ d hd))) hd'

end GsqgSingular.Causal.Observed.EndMap.Sharp
