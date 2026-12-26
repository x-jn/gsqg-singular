/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyKernelPV
public import GsqgSingular.EarlyProfileJets

@[expose] public section

/-!
# Dependence of the true background velocity on the strip data

Use the topology of local joint continuity with finitely many spatial
derivatives. A compact tube near each observation point supplies the
majorant for the principal value. No global sup topology on the path is
used, including at the ends of the early time interval.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff Topology

namespace GsqgSingular.EarlyKernel
open EarlyProfile

variable {P : Type*} [TopologicalSpace P] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P → Point → E} {d C : ℝ} {k : Field} {n : ℕ}

omit [NormedSpace ℝ E] in
private theorem bound_near (hf : Continuous f.uncurry) (p : P)
    {K : Set Point} (hK : IsCompact K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ q in 𝓝 p, ∀ x ∈ K, ‖f q x‖ ≤ A := by
  have hs : Continuous (f p) := hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hs.continuousOn
  let U := {z : P × Point | ‖f z.1 z.2‖ < |B|+1}
  have hu : IsOpen U := isOpen_lt hf.norm continuous_const
  have hp : ({p} : Set P) ×ˢ K ⊆ U := by
    rintro ⟨q,x⟩ ⟨hq,hx⟩
    change q = p at hq
    subst q
    exact lt_of_le_of_lt ((hB x hx).trans (le_abs_self _)) (lt_add_one _)
  obtain ⟨u,v,h₁,_,h₂,h₃,h₄⟩ := generalized_tube_lemma isCompact_singleton hK hu hp
  refine ⟨|B|+1, by positivity, ?_⟩
  filter_upwards [h₁.mem_nhds (singleton_subset_iff.mp h₂)] with q hq x hx
  exact (show ‖f q x‖ < |B|+1 from h₄ (mk_mem_prod hq (h₃ hx))).le

variable [FirstCountableTopology P]

namespace LocalKernel

theorem joint [CompleteSpace E] (hk : LocalKernel k d C) (hf : CJets (n+1) f) :
    Continuous (fun z : P × Point => applyPV k (f z.1) z.2) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hc := isCompact_closedBall x.2 (1+d)
  obtain ⟨A,ha,hA⟩ := bound_near hf.continuous x.1 hc
  obtain ⟨B,hb,hB⟩ := bound_near hf.deriv.continuous x.1 hc
  let F := fun y : P × Point => part k (f y.1) y.2
  refine continuousAt_of_dominated (F := F)
    (Eventually.of_forall fun y => hk.part_measurable (hf.slice y.1).continuous y.2)
    ?_ (hk.bound.integrable.mul_const (2 * (A+B))) ?_
  · have hp : Tendsto (@Prod.fst P Point) (𝓝 x) (𝓝 x.1) := continuous_fst.tendsto x
    have hq : Tendsto (@Prod.snd P Point) (𝓝 x) (𝓝 x.2) := continuous_snd.tendsto x
    filter_upwards [hp.eventually hA, hp.eventually hB,
      hq.eventually (Metric.ball_mem_nhds x.2 zero_lt_one)]
      with y hy₀ hy₁ hy
    have hs : Metric.closedBall y.2 d ⊆ Metric.closedBall x.2 (1+d) := by
      intro w hw
      rw [Metric.mem_closedBall] at hw ⊢
      linarith [dist_triangle w y.2 x.2, Metric.mem_ball.mp hy]
    exact Eventually.of_forall (hk.part_bound ((hf.slice y.1).of_le (by simp)) (by positivity)
      (fun w hw => (hy₀ w (hs hw)).trans (le_add_of_nonneg_right hb))
      (fun w hw => (hy₁ w (hs hw)).trans (by linarith)))
  · filter_upwards with z
    have h : Continuous (fun y : P × Point => f y.1 (y.2-z)) :=
      hf.continuous.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
    exact (continuous_const.smul (h.sub hf.continuous)).continuousAt

theorem jets [CompleteSpace E] (hk : LocalKernel k d C) (hf : CJets (n+1) f) :
    CJets n (fun p => applyPV k (f p)) := by
  induction n generalizing E with
  | zero => exact CJets.of_continuous (hk.joint hf)
  | succ n ih =>
    refine CJets.succ (fun p => hk.regular (hf.slice p)) (hk.joint hf) ?_
    have he : (fun p => fderiv ℝ (applyPV k (f p))) =
        fun p => applyPV k (fderiv ℝ (f p)) := by
      funext p x
      have h : ContDiff ℝ 2 (f p) :=
        (hf.slice p).of_le (by exact_mod_cast (show 2 ≤ n+1+1 by omega))
      exact (hk.derivative h x).fderiv
    rw [he]
    exact ih hf.deriv

end LocalKernel

theorem Kd_jets {α : ℝ} (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    {W : P → Field} (hW : CJets (n+1) W) :
    CJets n (fun p => Kd α d (W p)) :=
  ((kd_local ha hb hd false).jets hW).prod ((kd_local ha hb hd true).jets hW)

theorem Kd_spatial {α S : ℝ} (ha : 1 < α) (hb : α < 2) (hd : 0 < d)
    {W : Path} (hW : Spatial S (n+1) W) :
    Spatial S n (fun t => Kd α d (W t)) :=
  spatial_iff.mpr (Kd_jets ha hb hd (spatial_iff.mp hW))

end GsqgSingular.EarlyKernel
