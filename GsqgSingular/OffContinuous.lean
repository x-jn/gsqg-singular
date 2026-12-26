/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffRows
public import GsqgSingular.OffLimitSpec

@[expose] public section

/-! # Closing a scalar at its terminal trace -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.OffCenter

open MeasureTheory Metric SmoothLimit SmoothStability
open Scales LayerScale FrameChain TrialUpdate
open FiniteHistory (datum strip caps physical)
open StripLimit (Expansion InitialJets)
open scoped ContDiff ENNReal Topology
variable {α b first c C c' C' S r t : ℝ} {W : ℕ → Schauder.Window}
  {q : StripLimit.Profile} {g : LayerScale.Rows} {a : StripLimit.Amplitude}
  {θ : ℕ → Path} {u : ℕ → Velocity}
  {f : ℕ → Smooth} {i j k n m : ℕ}

set_option maxHeartbeats 2000000
set_option maxRecDepth 7500

open StripLimit (closeScalar)
variable {T : ℝ} {F : Field} {v : Field} {p : Path} {V : Velocity}

/- Scalar version of the endpoint argument in SmoothTraceHolder.lean. -/
theorem closed_uniform (h : TendstoUniformly p v (𝓝[<] T)) :
    TendstoUniformly (closeScalar T p v) v (𝓝 T) := by
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  rw [← nhdsLT_sup_nhdsGE T, eventually_sup]
  constructor
  · filter_upwards [self_mem_nhdsWithin, Metric.tendstoUniformly_iff.mp h ε he] with t ht hh
    rw [closeScalar, ite_eq_left (show t < T from ht)]
    exact hh
  · filter_upwards [self_mem_nhdsWithin] with t ht
    intro x
    rw [closeScalar, ite_eq_right (not_lt.mpr (show T ≤ t from ht)), dist_self]
    exact he

theorem close_continuous
    (hs : ∀ b : ℝ, 0 < b → b < T → Solves α F b p V)
    (hv : Continuous v) (h : TendstoUniformly p v (𝓝[<] T)) :
    ContinuousOn (Function.uncurry (closeScalar T p v)) (Icc 0 T ×ˢ (univ : Set Point)) := by
  rintro ⟨t,x⟩ htx
  rcases htx.1.2.eq_or_lt with he | ht
  · change t = T at he
    subst t
    refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff'.mpr ?_)
    intro ε hε
    have he := Metric.tendstoUniformly_iff.mp (closed_uniform h) (ε/2) (half_pos hε)
    have hx := Metric.continuousAt_iff'.mp (hv.continuousAt (x := x)) (ε/2) (half_pos hε)
    filter_upwards [(continuous_fst.tendsto (T,x)).eventually he,
      (continuous_snd.tendsto (T,x)).eventually hx] with pt hp hy
    change dist (closeScalar T p v pt.1 pt.2) (closeScalar T p v T x) < ε
    rw [show closeScalar T p v T = v by simp [closeScalar]]
    exact (dist_triangle _ (v pt.2) _).trans_lt
      ((add_lt_add ((dist_comm _ _).trans_lt (hp pt.2)) hy).trans_eq (add_halves ε))
  · obtain ⟨b, htb, hbt⟩ := exists_between ht
    have hb := hs b (htx.1.1.trans_lt htb) hbt
    let A := Icc 0 T ×ˢ (univ : Set Point)
    have hN : ∀ᶠ p in 𝓝[A] (t,x), p.1 < b :=
      ((continuous_fst.tendsto (t,x)).eventually (gt_mem_nhds htb)).filter_mono
        nhdsWithin_le_nhds
    have hmem : Icc 0 b ×ˢ (univ : Set Point) ∈ 𝓝[A] (t,x) := by
      filter_upwards [self_mem_nhdsWithin, hN] with pt hp hp'
      exact ⟨⟨hp.1.1, hp'.le⟩, trivial⟩
    have hc := hb.smooth.continuousOn (x := (t,x))
      (show (t,x) ∈ Icc 0 b ×ˢ (univ : Set Point) from ⟨⟨htx.1.1, htb.le⟩, trivial⟩)
    refine (hc.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq_of_mem ?_ htx
    filter_upwards [hN] with pt hp
    change closeScalar T p v pt.1 pt.2 = p pt.1 pt.2
    rw [closeScalar, ite_eq_left (hp.trans hbt)]

theorem LocalBounds.along (h : LocalBounds T θ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    LocalBounds T (θ ∘ φ) := by
  intro x hx
  obtain ⟨r,hr,h'⟩ := h x hx
  refine ⟨r,hr,fun m => ?_⟩
  obtain ⟨B,hB⟩ := h' m
  exact ⟨B,hφ.tendsto_atTop.eventually hB⟩

theorem LocalBounds.sub_const (h : LocalBounds T θ) (a : ℝ) :
    LocalBounds T (fun n t x => θ n t x - a) := by
  intro x hx
  obtain ⟨r,hr,h'⟩ := h x hx
  refine ⟨r,hr,fun m => ?_⟩
  obtain ⟨B,hB⟩ := h' m
  refine ⟨B + |a|,?_⟩
  filter_upwards [hB] with n hn
  intro t ht w hw y hy
  have h₀ := hn t ht w hw y hy
  cases w with
  | nil => exact (abs_sub _ _).trans (add_le_add h₀ le_rfl)
  | cons d w =>
    simpa only [differential,fderiv_sub_const] using
      h₀.trans (le_add_of_nonneg_right (abs_nonneg a))

end GsqgSingular.OffCenter
