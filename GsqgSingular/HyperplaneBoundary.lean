module

public import GsqgSingular.HyperplaneFullTrace

@[expose] public section

/-!
# Uniqueness from the geometric endpoint conditions

A single terminal bracket and the initial complex normal line
determine the entire solution. This gives a characterization directly
in the original graph variables without minimizing over continuations.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open Set MeasureTheory Filter GsqgSingular.Propagator
open Band (Scales Profile)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε a t δ k u e L μ l η r₀ : ℝ}
variable {Y : Graph ν} {N f g : ℝ → FullGraph ν} {z : ℂ}

namespace Schedule

variable (w : Schedule a t δ) (s : Scales q R ε) (p : Profile ε ν) (hk : 0 ≤ k)

omit [IsProbabilityMeasure ν] in
theorem asEnergy_zero (k : ℝ) : w.asEnergy s p k (0 : ℝ → FullGraph ν) = 0 := by
  funext r
  simp only [asEnergy,graphForcing,Pi.zero_apply,smul_zero,map_zero]

theorem graph_homogeneous {Y : ℝ → FullGraph ν} (hY : w.GraphSolution q k 0 t (Y t) Y) :
    (w.evolution s p hk).complexified.Orbit 0 (fun r => (graphEquiv s p).symm (Y r)) := by
  have h := w.graph_to_solve s p hk hY
  rw [w.asEnergy_zero] at h
  exact ⟨h.1,h.2.2⟩

theorem graphBracket_pull (y x : FullGraph ν) :
    graphBracket s p y x =
      hBracket (w.evolution s p hk).complexified.J (unitI _)
        ((graphEquiv s p).symm y) ((graphEquiv s p).symm x) := rfl

include hk in
theorem graph_bracket_integral {Y X : ℝ → FullGraph ν} (hat : a ≤ t) (hY : w.GraphSolution q k 0 t (Y t) Y)
    (hX : w.GraphSolution q k N a (X a) X) (hN : IntervalIntegrable N volume a t) :
    graphBracket s p (Y t) (X t) - graphBracket s p (Y a) (X a) =
      ∫ r in a..t, graphBracket s p (Y r) (w.graphForcing k N r) := by
  let S := w.evolution s p hk
  have hy := w.graph_homogeneous s p hk hY
  have h := w.graph_to_solve s p hk hX
  have hx : S.complexified.Orbit (w.asEnergy s p k N)
      (fun r => (graphEquiv s p).symm (X r)) := ⟨h.1,h.2.2⟩
  have hi := S.compatible.bracket_integral hy hx (w.asEnergy_integrable s p hat k hN)
    (left_mem_Icc.mpr hat) (right_mem_Icc.mpr hat)
  have he := congrArg₂ (fun u v : ℂ => u - v)
    (w.graphBracket_pull s p hk (Y t) (X t)) (w.graphBracket_pull s p hk (Y a) (X a))
  refine he.trans (hi.trans ?_)
  apply intervalIntegral.integral_congr
  intro r _
  exact (w.graphBracket_pull s p hk (Y r) (w.graphForcing k N r)).symm

theorem graph_target (hat : a ≤ t) (Y : Graph ν) (hN : IntervalIntegrable N volume a t)
    (hf : w.GraphSolution q k N a (f a) f) :
    graphBracket s p (graphMap s p Y) (f t) -
        graphBracket s p (w.normalGraph s p hk Y a) (f a) =
      ∫ r in a..t, graphBracket s p (w.normalGraph s p hk Y r) (w.graphForcing k N r) := by
  have hW := w.normalGraph_solves s p hk hat Y
  have hw : w.GraphSolution q k 0 t (w.normalGraph s p hk Y t)
      (w.normalGraph s p hk Y) := ⟨hW.1,rfl,hW.2.2⟩
  have he := w.graph_bracket_integral s p hk hat hw hf hN
  rwa [hW.2.1] at he

structure GraphLine (Y : Graph ν) (N : ℝ → FullGraph ν) (z : ℂ)
    (X : ℝ → FullGraph ν) : Prop where
  solution : w.GraphSolution q k N a (X a) X
  line : ∃ c : ℂ, X a = c • graphFlat s p (w.normalGraph s p hk Y a)
  terminal : graphBracket s p (graphMap s p Y) (X t) = z

variable {w s p hk}

theorem GraphLine.unique (hf : w.GraphLine s p hk Y N z f)
    (hg : w.GraphLine s p hk Y N z g) (hat : a ≤ t) (hy : Y ≠ 0)
    (hN : IntervalIntegrable N volume a t) : EqOn f g (Icc a t) := by
  obtain ⟨c,hc⟩ := hf.line
  obtain ⟨d,hd⟩ := hg.line
  have h := (w.graph_target s p hk hat Y hN hf.solution).trans
    (w.graph_target s p hk hat Y hN hg.solution).symm
  rw [hf.terminal,hg.terminal,hc,hd] at h
  have he := congrArg (fun z' => z - z') h
  simp only [sub_sub_cancel] at he
  have hcd := graphBracket_flat_injective s p (w.normalGraph_nonzero s p hk hy
    (left_mem_Icc.mpr hat)) he
  have h₀ : f a = g a := by rw [hc,hd,hcd]
  have H := hf.solution
  rw [h₀] at H
  exact solves_unique (w.graphField_continuousOn s p hk) (w.graphForcing_integrable hat k hN)
    (left_mem_Icc.mpr hat) ((w.graphSolution_iff s p k).mp H)
    ((w.graphSolution_iff s p k).mp hg.solution)

omit [IsProbabilityMeasure ν] in
theorem GraphSolution.first (h : w.GraphSolution q k N a (f a) f) (hu : u ∈ Icc a t) :
    (w.restrict le_rfl hu.2).GraphSolution q k N a (f a) f := by
  refine ⟨h.1.mono (uIcc_subset_uIcc_left (Icc_subset_uIcc hu)),rfl,?_⟩
  filter_upwards [h.2.2] with r hr hr'
  exact hr (Icc_subset_Icc_right hu.2 hr')

end Schedule

namespace Window

variable {w : Schedule a t δ} {P : Graph ν →L[ℝ] Graph ν}
variable (v : Window ν q R L μ l k η r₀ e w P Y)
variable (s : Scales q R ε) (p : Profile ε ν)

theorem fullPath_line (hN : IntervalIntegrable N volume a t) :
    (w.restrict le_rfl v.ending_mem.2).GraphLine s p v.freq.1.le Y N 0
      (v.fullPath s p hN) :=
  ⟨(v.fullPath_solves s p hN).first v.ending_mem,v.fullPath_initial s p hN,
    v.fullPath_terminal s p hN⟩

theorem fullPath_unique (hN : IntervalIntegrable N volume a t)
    (hg : w.GraphSolution q k N a (g a) g)
    (hl : ∃ c : ℂ, g a = c • graphFlat s p (v.normalPath s p a))
    (ht : graphBracket s p (graphMap s p Y) (g v.ending) = 0) :
    EqOn g (v.fullPath s p hN) (Icc a t) := by
  have hu := v.ending_mem
  have h : (w.restrict le_rfl hu.2).GraphLine s p v.freq.1.le Y N 0 g :=
    ⟨hg.first hu,hl,ht⟩
  have hi := hN.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hu))
  have he := h.unique (v.fullPath_line s p hN) hu.1 v.choice.nonzero hi
  have ha := hu.1.trans hu.2
  have h₀ : g a = v.fullPath s p hN a := he (left_mem_Icc.mpr hu.1)
  rw [h₀] at hg
  exact solves_unique (w.graphField_continuousOn s p v.freq.1.le)
    (w.graphForcing_integrable ha k hN) (left_mem_Icc.mpr ha)
    ((w.graphSolution_iff s p k).mp hg)
    ((w.graphSolution_iff s p k).mp (v.fullPath_solves s p hN))

end Window
end GsqgSingular.Hyperplane
