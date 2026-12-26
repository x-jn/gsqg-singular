module

public import GsqgSingular.PropagatorBounds
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section

/-! # Stability in the topology of ev:cont

A comparison at a point of maximal error absorbs the small integrated
change in the generator. Thus the propagator is continuous in the L¹
operator norm, uniformly over both times. Data may be prescribed at
moving times, and the source is allowed to converge in L¹ alone.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set Filter MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A B : ℝ → E →L[ℝ] E} {a b s t u M C : ℝ}
    {X Y F G : ℝ → E} {x y : E}
    (hA : ContinuousOn A (Icc a b))

private theorem absorb {d p q δ : ℝ} (hd : 0 ≤ d) (hδ : M * δ ≤ 1 / 2)
    (h : d ≤ M * (p + ((C + d) * δ + q))) :
    d ≤ 2 * M * (p + (C * δ + q)) := by
  linarith only [h, mul_le_mul_of_nonneg_right hδ hd]

/-- A perturbation estimate in terms of the unperturbed path alone.
The two data need not be imposed at the same time. -/
theorem norm_sub_le_perturb (hB : ContinuousOn B (Icc a b))
    (hF : IntervalIntegrable F volume a b) (hG : IntervalIntegrable G volume a b)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hX : Solves A F a b u x X) (hY : Solves B G a b s y Y)
    (hM : 0 ≤ M) (hP : ∀ v ∈ Icc a b, ∀ w ∈ Icc a b, ‖flow hA v w‖ ≤ M)
    (hC : ∀ r ∈ Icc a b, ‖X r‖ ≤ C)
    (hδ : M * (∫ r in a..b, ‖A r - B r‖) ≤ 1 / 2) :
    ‖X t - Y t‖ ≤ 2 * M * (‖X s - y‖ + (C * (∫ r in a..b, ‖A r - B r‖) +
      ∫ r in a..b, ‖F r - G r‖)) := by
  have hX' : Solves A F a b s (X s) X := ⟨hX.1,rfl,hX.2.2⟩
  have hc := ((solves_iff_mild hA hF hs).mp hX').1
  have hd := ((solves_iff_mild hB hG hs).mp hY).1
  obtain ⟨w,hw,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ (hc.sub hd).norm
  have hY' (r : ℝ) (hr : r ∈ Icc a b) : ‖Y r‖ ≤ C + ‖X w - Y w‖ := by
    calc
      ‖Y r‖ = ‖X r - (X r - Y r)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖X r‖ + ‖X r - Y r‖ := _root_.norm_sub_le _ _
      _ ≤ _ := add_le_add (hC r hr) (hmax hr)
  have hb := norm_sub_le hA hB hF hG hs hw hX' hY hM (fun _ hv => hP _ hv _ hw) hY'
  exact (hmax ht).trans (absorb (norm_nonneg _) hδ hb)

/-- Operator-norm perturbation on the entire time square. -/
theorem norm_flow_sub_le (hB : ContinuousOn B (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hM : 0 ≤ M) (hP : ∀ v ∈ Icc a b, ∀ w ∈ Icc a b, ‖flow hA v w‖ ≤ M)
    (hδ : M * (∫ r in a..b, ‖A r - B r‖) ≤ 1 / 2) :
    ‖flow hA s t - flow hB s t‖ ≤ 2 * M ^ 2 * (∫ r in a..b, ‖A r - B r‖) := by
  have hd : 0 ≤ ∫ r in a..b, ‖A r - B r‖ :=
    intervalIntegral.integral_nonneg (hs.1.trans hs.2) (fun _ _ => norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have hC (r : ℝ) (hr : r ∈ Icc a b) : ‖flow hA s r z‖ ≤ M * ‖z‖ :=
    (flow hA s r).le_of_opNorm_le (hP _ hs _ hr) _
  have hi : IntervalIntegrable (fun _ : ℝ => (0 : E)) volume a b :=
    intervalIntegrable_const
  have h := norm_sub_le_perturb hA hB hi hi hs ht (flow_solves hA hs z)
    (flow_solves hB hs z) hM hP hC hδ
  simp only [flow_self hA hs, sub_self, norm_zero, intervalIntegral.integral_zero,
    zero_add, add_zero] at h
  change ‖flow hA s t z - flow hB s t z‖ ≤ _
  exact h.trans_eq (by ring)

section Convergence

variable {ι : Type*} {l : Filter ι}
    {A' : ι → ℝ → E →L[ℝ] E} {F' : ι → ℝ → E} {x' : ι → E} {s' : ι → ℝ}

/-- Propagator stability uniform in both departure and arrival time. -/
theorem flow_tendstoUniformlyOn (hA' : ∀ i, ContinuousOn (A' i) (Icc a b))
    (ha : Tendsto (fun i => ∫ r in a..b, ‖A r - A' i r‖) l (𝓝 0)) :
    TendstoUniformlyOn (fun i (p : ℝ × ℝ) => flow (hA' i) p.1 p.2)
      (fun p => flow hA p.1 p.2) l (Icc a b ×ˢ Icc a b) := by
  obtain ⟨M,hM,hP⟩ := flow_bound_exists hA
  have hm := ha.const_mul M
  have hb := ha.const_mul (2 * M ^ 2)
  rw [mul_zero] at hm hb
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hm.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num)),
    hb.eventually (gt_mem_nhds hε)] with i hi he
  intro p hp
  rw [dist_eq_norm]
  exact (norm_flow_sub_le hA (hA' i) hp.1 hp.2 hM.le hP (le_of_lt hi)).trans_lt he

include hA in
/-- Stability of an arbitrary strong solution family in the uniform norm.
Only the fixed solution must be bounded, which follows from compactness. -/
theorem solves_tendstoUniformlyOn {X' : ι → ℝ → E}
    (hA' : ∀ i, ContinuousOn (A' i) (Icc a b))
    (hF : IntervalIntegrable F volume a b) (hF' : ∀ i, IntervalIntegrable (F' i) volume a b)
    (hs : s ∈ Icc a b) (hs' : ∀ i, s' i ∈ Icc a b)
    (hX : Solves A F a b s x X) (hX' : ∀ i, Solves (A' i) (F' i) a b (s' i) (x' i) (X' i))
    (ha : Tendsto (fun i => ∫ r in a..b, ‖A r - A' i r‖) l (𝓝 0))
    (hf : Tendsto (fun i => ∫ r in a..b, ‖F r - F' i r‖) l (𝓝 0))
    (hu : Tendsto s' l (𝓝 s)) (hx : Tendsto x' l (𝓝 x)) :
    TendstoUniformlyOn X' X l (Icc a b) := by
  obtain ⟨M,hM,hP⟩ := flow_bound_exists hA
  have hc := ((solves_iff_mild hA hF hs).mp hX).1
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hu' : Tendsto s' l (𝓝[Icc a b] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu,.of_forall hs'⟩
  have hxs : Tendsto (fun i => X (s' i)) l (𝓝 x) := by
    rw [← hX.2.1]
    exact (hc s hs).tendsto.comp hu'
  have hm := ha.const_mul M
  rw [mul_zero] at hm
  have hb := (((hxs.sub hx).norm.add ((ha.const_mul C).add hf)).const_mul (2 * M))
  simp only [sub_self, norm_zero, mul_zero, zero_add] at hb
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hm.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num)),
    hb.eventually (gt_mem_nhds hε)] with i hi he
  intro t ht
  rw [dist_eq_norm]
  exact (norm_sub_le_perturb hA (hA' i) hF (hF' i) (hs' i) ht hX (hX' i)
    hM.le hP hC (le_of_lt hi)).trans_lt he

/-- L¹ stability for the selected path of the initial-value problem. -/
theorem solveInt_tendstoUniformlyOn
    (hA' : ∀ i, ContinuousOn (A' i) (Icc a b))
    (hF : IntervalIntegrable F volume a b) (hF' : ∀ i, IntervalIntegrable (F' i) volume a b)
    (hs : s ∈ Icc a b) (hs' : ∀ i, s' i ∈ Icc a b)
    (ha : Tendsto (fun i => ∫ r in a..b, ‖A r - A' i r‖) l (𝓝 0))
    (hf : Tendsto (fun i => ∫ r in a..b, ‖F r - F' i r‖) l (𝓝 0))
    (hu : Tendsto s' l (𝓝 s)) (hx : Tendsto x' l (𝓝 x)) :
    TendstoUniformlyOn (fun i => solveInt (hA' i) (hF' i) (s' i) (x' i))
      (solveInt hA hF s x) l (Icc a b) :=
  solves_tendstoUniformlyOn hA hA' hF hF' hs hs' (solveInt_solves hA hF hs x)
    (fun i => solveInt_solves (hA' i) (hF' i) (hs' i) (x' i)) ha hf hu hx

end Convergence

end GsqgSingular.Propagator
