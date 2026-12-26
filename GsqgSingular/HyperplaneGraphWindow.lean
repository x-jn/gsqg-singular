module

public import GsqgSingular.HyperplaneGraphInitial

@[expose] public section

/-!
# The physical terminal choice and its exact initial value

The two possible terminal times are treated on their own restricted
intervals. Both operators used to transport the terminal graph give
the same path, so the normal-line characterization of the two-window
solution recovers the explicit initial formula.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open Set MeasureTheory Filter GsqgSingular.Propagator
open Band (Scales Profile)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε a t δ k M r u e L μ l η r₀ : ℝ}

namespace Schedule

theorem GraphBounds.restrict {w : Schedule a t δ} {s : Scales q R ε} {p : Profile ε ν}
    (h : w.GraphBounds s p k M) (hr : a ≤ r) (hu : u ≤ t) :
    (w.restrict hr hu).GraphBounds s p k M :=
  ⟨h.pos,h.one,fun v hv => h.normA v (Icc_subset_Icc hr hu hv),
    fun v hv => h.normH v (Icc_subset_Icc hr hu hv)⟩

theorem normalGraph_eq (w : Schedule a t δ) (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 ≤ k) (Y : Graph ν) (hr : r ∈ Icc a t) :
    w.normalGraph s p hk Y r = w.graphNormal s p hk (graphMap s p Y) r :=
  (transfer_flow (w.evolution s p hk).contA (w.graphField_continuousOn s p hk)
    (graphMap s p) (fun v _ => w.real_intertwine s p hk v)
    (right_mem_Icc.mpr (hr.1.trans hr.2)) hr Y).symm

end Schedule

namespace Window

variable {w : Schedule a t δ} {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}
variable (v : Window ν q R L μ l k η r₀ e w P Y)
variable (s : Scales q R ε) (p : Profile ε ν)
variable {N : ℝ → FullGraph ν} (hN : IntervalIntegrable N volume a t)

theorem graph_plane :
    graphMap s p Y ≠ 0 ∧ graphBracket s p (graphMap s p Y) (graphMap s p Y) = 0 ∧
      ∀ f, graphBracket s p (graphMap s p Y) f = 0 →
        0 ≤ w.formAt s p k v.ending f := by
  refine ⟨graphMap_ne_zero s p v.choice.nonzero,?_,?_⟩
  · rw [← graphEquiv_realCopy,graphBracket_pair]
    exact realCopy_isotropic _ _
  let W := w.restrict le_rfl v.ending_mem.2
  apply (W.graphPlane_iff s p v.freq.1.le v.ending (graphMap s p Y)).mpr
  rw [← graphEquiv_realCopy,ContinuousLinearEquiv.symm_apply_apply]
  have h : (W.evolution s p v.freq.1.le).NonnegOnPlane v.ending Y := v.ending_plane s p
  exact h.complexified

theorem fullPath_start :
    v.fullPath s p hN a =
      (w.restrict le_rfl v.ending_mem.2).graphStart s p v.freq.1.le (graphMap s p Y) 0 N := by
  let W := w.restrict le_rfl v.ending_mem.2
  let y := graphMap s p Y
  let X := v.fullPath s p hN
  have hv : W.GraphLine s p v.freq.1.le Y N 0 X := v.fullPath_line s p hN
  have hu := v.ending_mem
  have ha := left_mem_Icc.mpr hu.1
  have he := W.normalGraph_eq s p v.freq.1.le Y ha
  have hy : W.graphNormal s p v.freq.1.le y a ≠ 0 := by
    unfold y
    rw [← he]
    exact v.normalPath_nonzero s p ha
  have hi := hN.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hu))
  have ht := (W.graph_target_iff s p v.freq.1.le hu.1 y 0 hi hv.solution).mp hv.terminal
  obtain ⟨c,hc⟩ := hv.line
  rw [he] at hc
  rw [hc] at ht
  have hz := graphPoint_bracket s p hy (W.graphTarget s p v.freq.1.le y 0 N)
  unfold graphPoint at hz
  have hd := graphBracket_flat_injective s p hy (ht.trans hz.symm)
  rw [hd] at hc
  exact hc

theorem fullPath_bound (hB : w.GraphBounds s p k M) (hr : r ∈ Icc a v.ending) :
    ‖v.fullPath s p hN r‖ ≤ 6 * factor (δ/2) M * Real.sqrt (factor (δ/2) M) *
      ∫ u in a..v.ending, |w.lam u*k| * ‖N u‖ := by
  let W := w.restrict le_rfl v.ending_mem.2
  have hu := v.ending_mem
  have hi := hN.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hu))
  obtain ⟨hy,his,ht⟩ := v.graph_plane s p
  obtain ⟨f,hf,_,_,hb⟩ := W.graph_control s p v.freq.1.le hu.1
    (hB.restrict le_rfl hu.2) hy his ht 0 hi
  have hX := (v.fullPath_line s p hN).solution
  rw [v.fullPath_start s p hN] at hX
  have he : v.fullPath s p hN r = f r :=
    solves_unique (W.graphField_continuousOn s p v.freq.1.le)
      (W.graphForcing_integrable hu.1 k hi) (left_mem_Icc.mpr hu.1)
      ((W.graphSolution_iff s p k).mp hX) ((W.graphSolution_iff s p k).mp hf) hr
  have h := hb r hr
  rw [norm_zero,mul_zero,zero_div,zero_add] at h
  rw [he]
  exact h

end Window
end GsqgSingular.Hyperplane
