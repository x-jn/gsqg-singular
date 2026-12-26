module

public import GsqgSingular.PropagatorCompatibility
public import GsqgSingular.PropagatorNormalPath
public import GsqgSingular.PropagatorWindowTrace

@[expose] public section

/-! # Smoothness of the selected initial value at fixed scales

The polynomial trace bound holds eventually for each finite order.
The smoothness assertion below holds at every admissible
scale and gives one representative simultaneously at all orders.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set MeasureTheory Filter Horizontal Horizontal.VerticalJet
open scoped ContDiff
open Band (Scales density both)
open Hyperplane (Schedule FullGraph Graph Choice Window graphMap graphFlat atFrequency)

variable {ε α R a b d k h : ℝ} {φ : ℝ → ℝ}
    [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
    {S : Schedule a b d} {Y : Graph (density φ)}
    {P : Graph (density φ) →L[ℝ] Graph (density φ)}

theorem smooth_eigen (hk : k ≠ 0) (he : atFrequency σ w.bump.profile k 0 Y = h • Y) :
    w.SmoothGraph (graphMap σ w.bump.profile Y) := by
  intro m
  obtain ⟨_,_,hf⟩ := w.frozen_trace σ m
  obtain ⟨y,hy,_⟩ := hf hk Y he
  exact ⟨y,hy⟩

theorem smooth_terminal (hk : 0 < k) (hw : Choice (density φ) (α-1) k h P Y) :
    w.SmoothGraph (graphMap σ w.bump.profile Y) := by
  intro m
  obtain ⟨_,_,ht⟩ := w.terminal_trace σ m
  obtain ⟨y,hy,_⟩ := ht hk hw
  exact ⟨y,hy⟩

theorem smooth_initial_line (hab : a ≤ b) (hk : 0 ≤ k)
    (hy : w.SmoothGraph (graphMap σ w.bump.profile Y)) (c : ℂ) :
    w.SmoothGraph (c • graphFlat σ w.bump.profile (S.normalGraph σ w.bump.profile hk Y a)) := by
  intro m
  obtain ⟨y,he⟩ := hy m
  have ha := left_mem_Icc.mpr hab
  refine ⟨c • w.normalInitial S ha hk y,?_⟩
  rw [map_smul,w.normalInitial_embed S σ ha hk he]

include σ in
theorem smooth_homogeneous (hab : a ≤ b) (hk : 0 ≤ k)
    {X : ℝ → FullGraph (density φ)} (hX : S.GraphSolution (α-1) k 0 a (X a) X)
    (hx : w.SmoothGraph (X a)) :
    ∀ r ∈ Icc a b, w.SmoothGraph (X r) := by
  intro r hr m
  obtain ⟨x,hx⟩ := hx m
  have hN : IntervalIntegrable (0 : ℝ → Jet (domain ε) m) volume a b := intervalIntegrable_const
  obtain ⟨u,_,_,hu⟩ := w.jet_ivp σ S hk hN (left_mem_Icc.mpr hab) x
  have hn : (fun _ : ℝ => w.embed m (0 : Jet (domain ε) m)) = 0 := by
    funext
    exact map_zero _
  refine ⟨u r,hu X ?_ hr⟩
  simp only [Pi.zero_apply,hn,hx]
  exact hX

variable {e L l μ η r₀ : ℝ}
    (v : Window (density φ) (α-1) R L μ l k η r₀ e S P Y)
    {N : ℝ → FullGraph (density φ)}

theorem smooth_window_line (c : ℂ) :
    w.SmoothGraph (c • graphFlat σ w.bump.profile (v.normalPath σ w.bump.profile a)) :=
  w.smooth_initial_line σ (S := S.restrict le_rfl v.ending_mem.2) v.ending_mem.1 v.freq.1.le
    (w.smooth_terminal σ (mul_pos (v.tuned.pos σ w.bump.profile) v.freq.1) v.choice) c

theorem smooth_window_initial (hN : IntervalIntegrable N volume a b) :
    w.SmoothGraph (v.fullPath σ w.bump.profile hN a) := by
  obtain ⟨c,hc⟩ := v.fullPath_initial σ w.bump.profile hN
  rw [hc]
  exact w.smooth_window_line σ v c

theorem ev_trace_smooth (hN : IntervalIntegrable N volume a b) :
    ∃ f : ℝ → ℂ, ContDiffOn ℝ ∞ f (domain ε) ∧
      v.fullPath σ w.bump.profile hN a =ᵐ[both (density φ)] f :=
  w.smoothGraph_iff.mp (w.smooth_window_initial σ v hN)

end GsqgSingular.Propagator.StripProfile
