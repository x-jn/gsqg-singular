/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedTurnChain

@[expose] public section

/-!
# Passing the unit direction to the singular endpoint

The compactness argument requires convergence only at fixed times strictly
before the endpoint. No differentiability of the terminal flow is used.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn
open Scales FrameChain MovingFrame

variable {b K κ C : ℝ} {v : ℕ → ℝ → Point} {e : ℝ → Point} {s t : ℝ}

def Drift (b K C : ℝ) (v : ℕ → ℝ → Point) : Prop :=
  ∀ i : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 (T b), ∀ s ∈ Icc 0 (T b),
    ‖v n t - v n s‖ ≤ 4*K*size b (i+1) + 2*(C*H b i)*|t-s|

theorem drift_of_rows {N : ℕ → ℕ} {y : ℕ → ℕ → Stage b} {c τ : ℝ}
    (hN : Tendsto N atTop atTop) (hb : 8 ≤ b) (hK : 0 < K)
    (hs : ∀ n, Steps b K κ (N n) (y n))
    (hm : ∀ n, ∀ i ≤ N n, (y n i).admissible c C τ i) :
    Drift b K C (fun n => (y n (N n)).F.e) := by
  intro i
  filter_upwards [hN.eventually_ge_atTop i] with n hi
  exact fun _ ht _ hu => (hs n).drift hK hb hi (hm n i hi) ht hu

theorem size_zero (hb : 8 ≤ b) : Tendsto (fun i => size b (i+1)) atTop (𝓝 0) := by
  have h₁ : 1 < L b 0 := by
    rw [L_zero]
    exact Real.one_lt_exp_iff.mpr (by linarith)
  have h : Tendsto (fun i => L b (i+1)) atTop atTop := by
    have hc := (Ladder.tendsto_L h₁).comp (tendsto_add_atTop_nat 1)
    exact hc.congr (fun i => (ladder b (i+1)).1)
  simpa only [size,Function.comp_def,zero_pow (by decide : (39:ℕ) ≠ 0)] using
    (tendsto_inv_atTop_zero.comp h).pow 39

theorem Drift.control (h : Drift b K C v) (hb : 8 ≤ b) (ht : t ∈ Icc 0 (T b))
    {ε : ℝ} (he : 0 < ε) :
    ∃ A ∈ 𝓝[Icc 0 (T b)] t, ∀ᶠ n in atTop, ∀ s ∈ A, dist (v n s) (v n t) < ε := by
  have h₀ : Tendsto (fun i => 4*K*size b (i+1)) atTop (𝓝 0) := by
    simpa using (size_zero hb).const_mul (4*K)
  obtain ⟨i,hi⟩ := (h₀.eventually (gt_mem_nhds he)).exists
  have hc : Continuous (fun s => 4*K*size b (i+1) + 2*(C*H b i)*|s-t|) := by fun_prop
  have hh : ∀ᶠ s in 𝓝[Icc 0 (T b)] t,
      4*K*size b (i+1) + 2*(C*H b i)*|s-t| < ε :=
    (hc.continuousWithinAt.tendsto).eventually (gt_mem_nhds (by simpa using hi))
  refine ⟨{s | 4*K*size b (i+1) + 2*(C*H b i)*|s-t| < ε} ∩ Icc 0 (T b),
    inter_mem hh self_mem_nhdsWithin,?_⟩
  filter_upwards [h i] with n hn s hs
  rw [dist_eq_norm]
  exact (hn _ hs.2 _ ht).trans_lt hs.1

theorem Drift.endpoint (h : Drift b K C v) (hb : 8 ≤ b)
    (hp : ∀ t ∈ Ico 0 (T b), Tendsto (fun n => v n t) atTop (𝓝 (e t))) :
    ∃ w : Point, Tendsto (fun n => v n (T b)) atTop (𝓝 w) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  have h₀ := T_pos b
  have h₁ : T b ∈ Icc 0 (T b) := right_mem_Icc.mpr h₀.le
  have h₂ : 0 < ε/4 := by positivity
  obtain ⟨A,hA,hM⟩ := h.control hb h₁ h₂
  have : NeBot (𝓝[Ico 0 (T b)] (T b)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico h₀.ne]; exact h₁)
  have hA' : ∀ᶠ s in 𝓝[Ico 0 (T b)] (T b), s ∈ A :=
    nhdsWithin_mono _ Ico_subset_Icc_self hA
  obtain ⟨s,hs,hs'⟩ := (hA'.and self_mem_nhdsWithin).exists
  have hc : ∀ᶠ n in atTop, dist (v n (T b)) (e s) < ε/2 := by
    filter_upwards [hM,Metric.tendsto_nhds.mp (hp s hs') _ h₂] with n hn hn'
    have h₃ := hn s hs
    rw [dist_comm] at h₃
    linarith only [dist_triangle (v n (T b)) (v n s) (e s),h₃,hn']
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  refine ⟨N,fun m hm n hn => ?_⟩
  have h₃ := hN n hn
  rw [dist_comm] at h₃
  linarith only [hN m hm,h₃,dist_triangle (v m (T b)) (e s) (v n (T b))]

theorem Drift.uniform (h : Drift b K C v) (hb : 8 ≤ b)
    (hp : ∀ t ∈ Icc 0 (T b), Tendsto (fun n => v n t) atTop (𝓝 (e t))) :
    ContinuousOn e (Icc 0 (T b)) ∧ TendstoUniformlyOn v e atTop (Icc 0 (T b)) := by
  have hc : ContinuousOn e (Icc 0 (T b)) := by
    intro t ht
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨A,hA,hM⟩ := h.control hb ht (show 0 < ε/2 by positivity)
    filter_upwards [hA,self_mem_nhdsWithin] with s hs hs'
    exact lt_of_le_of_lt (le_of_tendsto ((hp s hs').dist (hp t ht))
      (hM.mono fun _ hn => (hn s hs).le)) (half_lt_self he)
  refine ⟨hc,?_⟩
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro t ht
  let L := (atTop : Filter ℕ) ×ˢ 𝓝[Icc 0 (T b)] t
  have h₁ : Tendsto (fun z : ℕ × ℝ => e z.2) L (𝓝 (e t)) :=
    (hc t ht).tendsto.comp tendsto_snd
  have h₂ : Tendsto (fun z : ℕ × ℝ => v z.1 z.2) L (𝓝 (e t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have he' : 0 < ε/2 := by positivity
    obtain ⟨A,hA,hM⟩ := h.control hb ht he'
    have ha : ∀ᶠ z : ℕ × ℝ in L, z.2 ∈ A := tendsto_snd.eventually hA
    have hm : ∀ᶠ z : ℕ × ℝ in L, ∀ s ∈ A, dist (v z.1 s) (v z.1 t) < ε/2 :=
      tendsto_fst.eventually hM
    have hd : ∀ᶠ z : ℕ × ℝ in L, dist (v z.1 t) (e t) < ε/2 :=
      tendsto_fst.eventually (Metric.tendsto_nhds.mp (hp t ht) _ he')
    filter_upwards [ha,hm,hd] with z ha hm hd
    linarith only [dist_triangle (v z.1 z.2) (v z.1 t) (e t),hm _ ha,hd]
  exact (h₁.prodMk_nhds h₂).mono_right (nhds_le_uniformity _)

theorem Drift.limit (h : Drift b K C v) (hb : 8 ≤ b)
    (hp : ∀ t ∈ Ico 0 (T b), Tendsto (fun n => v n t) atTop (𝓝 (e t)))
    (hu : ∀ n t, t ∈ Icc 0 (T b) → dot (v n t) (v n t) = 1) :
    ∃ w : ℝ → Point, EqOn w e (Ico 0 (T b)) ∧ ContinuousOn w (Icc 0 (T b)) ∧
      TendstoUniformlyOn v w atTop (Icc 0 (T b)) ∧
      (∀ t ∈ Icc 0 (T b), dot (w t) (w t) = 1) ∧
      ∀ i t, t ∈ Icc 0 (T b) → ∀ s ∈ Icc 0 (T b),
        ‖w t-w s‖ ≤ 4*K*size b (i+1) + 2*(C*H b i)*|t-s| := by
  obtain ⟨x,hx⟩ := h.endpoint hb hp
  let w := fun t => if t = T b then x else e t
  have he : EqOn w e (Ico 0 (T b)) := fun _ ht => ite_eq_right ht.2.ne
  have hw (t) (ht : t ∈ Icc 0 (T b)) : Tendsto (fun n => v n t) atTop (𝓝 (w t)) := by
    rcases ht.2.eq_or_lt with rfl | ht'
    · simpa only [w,ite_true] using hx
    rw [he ⟨ht.1,ht'⟩]
    exact hp _ ⟨ht.1,ht'⟩
  obtain ⟨hc,ht⟩ := h.uniform hb hw
  refine ⟨w,he,hc,ht,?_,?_⟩
  · intro t ht
    have hd : Continuous (fun z : Point => dot z z) := by unfold dot; fun_prop
    exact tendsto_nhds_unique (hd.continuousAt.tendsto.comp (hw t ht))
      (tendsto_const_nhds.congr (fun n => (hu n t ht).symm))
  intro i t ht s hs
  exact le_of_tendsto ((hw t ht).sub (hw s hs)).norm (h i |>.mono fun _ hn => hn t ht s hs)

end GsqgSingular.Causal.Observed.Turn
