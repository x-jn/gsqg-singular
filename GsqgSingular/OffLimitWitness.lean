/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OffLimitPuncture
public import GsqgSingular.StripLimitEndpoint

@[expose] public section

/-! # Fixed regular points with large derivatives through the terminal face -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace GsqgSingular.OffCenter

open StripLimit
open scoped NNReal

variable {T α L r : ℝ} {χ : Path} {v : Velocity} {z : Field}

set_option maxHeartbeats 1400000

/-- The terminal trace already has arbitrarily large derivatives at smooth
points of every punctured neighbourhood. The two points need not coincide. -/
theorem fixed_regular_points (ha : 1 < α) (hu : α ≤ 2) (hT : 0 < T)
    (hs : SpatiallySmooth T (closeScalar T χ z)) (hv : VectorSmooth T v)
    (hz : ContDiff ℝ 1 z) (hc : Continuous (v T))
    (hcrit : ¬ CriticalAtZero α z)
    (hn : ∀ W ∈ 𝓝 (0 : Point), ∀ C : ℝ≥0, ¬ LipschitzOnWith C (v T) W)
    (hr : 0 < r) (hL : 0 < L) :
    ∃ x y : Point, x ∉ range lattice ∧ ‖x‖ < r ∧ y ∉ range lattice ∧ ‖y‖ < r ∧
      L < ‖iteratedFDeriv ℝ 2 z x‖ ∧ L < ‖iteratedFDeriv ℝ 1 (v T) y‖ := by
  have ht := right_mem_Icc.mpr hT.le
  have hd (x : Point) (hx : x ∉ range lattice) : DifferentiableAt ℝ (fderiv ℝ z) x := by
    have h := hs.1 T ht x hx
    rw [show closeScalar T χ z T = z by simp [closeScalar]] at h
    exact (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  obtain ⟨x,hx,hxr,hxL⟩ := large_regular_derivative (hz.continuous_fderiv (by simp)) hd
    (critical_gradient_nonlip ha hu hcrit) hr hL
  obtain ⟨y,hy,hyr,hyL⟩ := large_regular_derivative hc
    (fun w hw => (hv.1 T ht w hw).differentiableAt (by simp)) hn hr hL
  rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv] at hxL
  rw [← norm_iteratedFDeriv_one] at hyL
  exact ⟨x,y,hx,hxr,hy,hyr,hxL,hyL⟩

private theorem fixed_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℕ → ℝ → Point → E} {f : ℝ → Point → E} {x : Point} {m : ℕ}
    (hT : 0 < T) (hx : x ∉ range lattice)
    (hc : ContinuousOn (fun w : ℝ × Point => iteratedFDeriv ℝ m (f w.1) w.2)
      (Icc 0 T ×ˢ (range lattice)ᶜ))
    (hp : TendstoUniformlyOn
      (fun n (w : ℝ × Point) => iteratedFDeriv ℝ m (F n w.1) w.2)
      (fun w : ℝ × Point => iteratedFDeriv ℝ m (f w.1) w.2)
      atTop (Icc 0 T ×ˢ {x}))
    (hb : L < ‖iteratedFDeriv ℝ m (f T) x‖) :
    ∃ N : ℕ, ∀ᶠ t in 𝓝[Icc 0 T] T, L < ‖iteratedFDeriv ℝ m (f t) x‖ ∧
      ∀ n ≥ N, L < ‖iteratedFDeriv ℝ m (F n t) x‖ := by
  obtain ⟨a,hL,ha⟩ := exists_between hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hp (a-L) (sub_pos.mpr hL))
  have hnear : Tendsto (fun t => (t,x)) (𝓝[Icc 0 T] T)
      (𝓝[Icc 0 T ×ˢ (range lattice)ᶜ] (T,x)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds,
        (show ∀ᶠ t in 𝓝[Icc 0 T] T, t ∈ Icc 0 T from self_mem_nhdsWithin).mono
          fun _ ht => ⟨ht,hx⟩⟩
  have h := ((hc (T,x) ⟨right_mem_Icc.mpr hT.le,hx⟩).tendsto.comp hnear).norm
  refine ⟨N,?_⟩
  filter_upwards [self_mem_nhdsWithin,h.eventually (lt_mem_nhds ha)] with t ht hat
  change a < ‖iteratedFDeriv ℝ m (f t) x‖ at hat
  refine ⟨hL.trans hat,fun n hn => ?_⟩
  have hdist := hN n hn (t,x) ⟨ht,mem_singleton x⟩
  change dist (iteratedFDeriv ℝ m (f t) x) (iteratedFDeriv ℝ m (F n t) x) < a-L at hdist
  rw [dist_eq_norm] at hdist
  have hle := (norm_sub_norm_le _ _).trans_lt hdist
  linarith only [hat,hle]

/-- Choose the points before the row and time. The threshold then holds
simultaneously for the singular orbit and the entire tail of the smooth
approximating sequence on one relative neighbourhood of the closed face. -/
theorem fixed_approximants {F : ℕ → Path} {V : ℕ → Velocity}
    (ha : 1 < α) (hu : α ≤ 2) (hT : 0 < T)
    (hs : SpatiallySmooth T (closeScalar T χ z)) (hv : VectorSmooth T v)
    (hz : ContDiff ℝ 1 z) (hc : Continuous (v T))
    (hcrit : ¬ CriticalAtZero α z)
    (hn : ∀ W ∈ 𝓝 (0 : Point), ∀ C : ℝ≥0, ¬ LipschitzOnWith C (v T) W)
    (hK : ∀ K : Set Point, IsCompact K → K ⊆ (range lattice)ᶜ → ∀ m : ℕ,
      TendstoUniformlyOn (fun n (w : ℝ × Point) => iteratedFDeriv ℝ m (F n w.1) w.2)
        (fun w : ℝ × Point => iteratedFDeriv ℝ m (closeScalar T χ z w.1) w.2)
        atTop (Icc 0 T ×ˢ K) ∧
      TendstoUniformlyOn (fun n (w : ℝ × Point) => iteratedFDeriv ℝ m (V n w.1) w.2)
        (fun w : ℝ × Point => iteratedFDeriv ℝ m (v w.1) w.2)
        atTop (Icc 0 T ×ˢ K))
    (hr : 0 < r) (hL : 0 < L) :
    ∃ (x y : Point) (N : ℕ),
      x ∉ range lattice ∧ ‖x‖ < r ∧ y ∉ range lattice ∧ ‖y‖ < r ∧
      ∀ᶠ t in 𝓝[Icc 0 T] T,
        L < ‖iteratedFDeriv ℝ 2 (closeScalar T χ z t) x‖ ∧
        L < ‖iteratedFDeriv ℝ 1 (v t) y‖ ∧
        ∀ n ≥ N, L < ‖iteratedFDeriv ℝ 2 (F n t) x‖ ∧
          L < ‖iteratedFDeriv ℝ 1 (V n t) y‖ := by
  obtain ⟨x,y,hx,hxr,hy,hyr,hxL,hyL⟩ :=
    fixed_regular_points ha hu hT hs hv hz hc hcrit hn hr hL
  have he : closeScalar T χ z T = z := by simp [closeScalar]
  rw [← he] at hxL
  obtain ⟨N,hN⟩ := fixed_order (F := F) (f := closeScalar T χ z) hT hx (hs.2 2)
    (hK {x} isCompact_singleton (singleton_subset_iff.mpr hx) 2).1 hxL
  obtain ⟨M,hM⟩ := fixed_order (F := V) (f := v) hT hy (hv.2 1)
    (hK {y} isCompact_singleton (singleton_subset_iff.mpr hy) 1).2 hyL
  refine ⟨x,y,max N M,hx,hxr,hy,hyr,?_⟩
  filter_upwards [hN,hM] with t ht ht'
  exact ⟨ht.1,ht'.1,fun n hn => ⟨ht.2 n (le_trans (le_max_left _ _) hn),
    ht'.2 n (le_trans (le_max_right _ _) hn)⟩⟩

end GsqgSingular.OffCenter
