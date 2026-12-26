/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OffLimitSelection

@[expose] public section

/-! # Prescribing the lifetime while retaining convergence of smooth solutions -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace GsqgSingular.OffCenter

open SmoothStability StripLimit

variable {α a S P : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 1600000
set_option maxRecDepth 7500

private def multiply (a : ℝ) (p : Smooth) : Smooth :=
  Spatial.product ⟨fun _ => a,contDiff_const,fun _ _ => rfl⟩ p

private theorem continuous_multiply (a : ℝ) : Continuous (multiply a) :=
  Spatial.continuous_product (show Continuous (fun _ : Smooth =>
    (⟨fun _ => a,contDiff_const,fun _ _ => rfl⟩ : Smooth)) from continuous_const) continuous_id

private theorem scaled_time (ha : 0 < a) (hd : a*P = S) {t : ℝ} (ht : t ∈ Icc 0 P) :
    a*t ∈ Icc 0 S :=
  ⟨mul_nonneg ha.le ht.1,(mul_le_mul_of_nonneg_left ht.2 ha.le).trans_eq hd⟩

private theorem scale_uniform {K : Set Point}
    {F : ℕ → ℝ × Point → E} {G : ℝ × Point → E}
    (ha : 0 < a) (hd : a*P = S)
    (h : TendstoUniformlyOn F G atTop (Icc 0 S ×ˢ K)) :
    TendstoUniformlyOn (fun n (w : ℝ × Point) => a • F n (a*w.1,w.2))
      (fun w => a • G (a*w.1,w.2)) atTop (Icc 0 P ×ˢ K) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε/a) (div_pos hε ha)] with n hn w hw
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha,← dist_eq_norm]
  exact (lt_div_iff₀' ha).mp (hn (a*w.1,w.2) ⟨scaled_time ha hd hw.1,hw.2⟩)

private theorem scale_orders {K : Set Point} {m : ℕ}
    {F : ℕ → ℝ → Point → E} {G : ℝ → Point → E}
    (ha : 0 < a) (hd : a*P = S) (hk : K ⊆ (range lattice)ᶜ)
    (hF : ∀ n, ∀ t ∈ Icc 0 S, ContDiff ℝ ∞ (F n t))
    (hG : ∀ t ∈ Icc 0 S, ∀ x ∉ range lattice, ContDiffAt ℝ ∞ (G t) x)
    (h : TendstoUniformlyOn
      (fun n (w : ℝ × Point) => iteratedFDeriv ℝ m (F n w.1) w.2)
      (fun w : ℝ × Point => iteratedFDeriv ℝ m (G w.1) w.2) atTop (Icc 0 S ×ˢ K)) :
    TendstoUniformlyOn
      (fun n (w : ℝ × Point) => iteratedFDeriv ℝ m (a • F n (a*w.1)) w.2)
      (fun w : ℝ × Point => iteratedFDeriv ℝ m (a • G (a*w.1)) w.2)
      atTop (Icc 0 P ×ˢ K) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (scale_uniform ha hd h) ε he] with n hn w hw
  have ht := scaled_time ha hd hw.1
  have hm : (m : ℕ∞ω) ≤ ∞ := by simp
  rw [iteratedFDeriv_const_smul_apply (a := a) ((hG _ ht _ (hk hw.2)).of_le hm),
    iteratedFDeriv_const_smul_apply (a := a) ((hF n _ ht).contDiffAt.of_le hm)]
  exact hn w hw

/-- Apply the same positive time and amplitude scaling to the limiting
orbit and to the entire approximating sequence of smooth solutions. -/
theorem SmoothApproximation.prescribe (h : SmoothApproximation α S)
    (ha : 1 < α) (hu : α < 2) (hp : 0 < P) : SmoothApproximation α P := by
  obtain ⟨p,χ,v,z,M,A,B,g,F,V,o,hχ,hv,hg,hs,hF,hV,hK⟩ := h
  let a := S/P
  have hpos : 0 < a := div_pos o.blowup.2.1 hp
  have hd : a*P = S := div_mul_cancel₀ S hp.ne'
  have he : closeScalar P (fun t => a • χ (a*t)) (a • z) =
      fun t => a • closeScalar S χ z (a*t) := by
    funext t
    have hx : a*t < S ↔ t < P := by rw [← hd,mul_lt_mul_iff_right₀ hpos]
    by_cases ht : t < P <;> simp only [closeScalar,hx,ht,ite_true,ite_false]
  refine ⟨multiply a p,fun t => a • χ (a*t),fun t => a • v (a*t),a • z,
    a*M,fun β => a*A β,fun β => a*B β,multiply a ∘ g,
    fun n t => a • F n (a*t),fun n t => a • V n (a*t),
    o.rescale ha hu hpos hd hp,?_,hv.scale hpos hd,
    ((continuous_multiply a).tendsto p).comp hg,?_,?_,scale_uniform hpos hd hV,?_⟩
  · rw [he]
    exact hχ.scale hpos hd
  · intro n
    have hh := Rescale.solves hpos (hs n).2
    rw [show S/a = P from (div_eq_iff hpos.ne').mpr (by rw [mul_comm,hd])] at hh
    exact ⟨DatumScale.datum hpos (hs n).1,hh⟩
  · rw [he]
    exact scale_uniform hpos hd hF
  intro K hc hk m
  rw [he]
  exact ⟨scale_orders hpos hd hk (fun n _ ht => (Lifetime.slice (hs n).2 ht).1)
      hχ.1 (hK K hc hk m).1,
    scale_orders hpos hd hk (fun n t ht => (hs n).2.velocitySmooth.comp_contDiff
        ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩))
      hv.1 (hK K hc hk m).2⟩

end GsqgSingular.OffCenter
