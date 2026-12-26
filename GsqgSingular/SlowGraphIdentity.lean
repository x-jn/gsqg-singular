/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphResult
public import GsqgSingular.WaveClockGraph

@[expose] public section

/-!
# The moving scalar and its level identities

The horizontal derivative is bounded uniformly over the whole time
interval. This supplies the hypothesis needed to differentiate the
potential and to identify the drift of the scalar.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set Filter
open scoped ENNReal ContDiff
namespace GsqgSingular.SlowGraph
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {T α ε H l A B R b : ℝ} {G : Grid} {m : ℕ} {C : Clock T}

namespace Clock

def finish (C : Clock T) : Time T := ⟨T,right_mem_Icc.mpr C.time.le⟩

def uniformDX (u : C.Paths G (domain ε) m) :=
  (C.dxCost * ‖u‖) / C.floorScale C.finish

theorem uniformDX_nonneg (u : C.Paths G (domain ε) m) : 0 ≤ uniformDX u :=
  div_nonneg (mul_nonneg C.dxCost_pos.le (norm_nonneg _)) (C.floor_pos _).le

theorem horizontalBound {u : C.Paths G (domain ε) m} {q : ℝ → ℝ}
    (h : GraphLevel.Admissible ε (Icc 0 T) q (graphPath u)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    GraphLevel.HorizontalBound (Icc 0 T) ε (graphPath u) t (uniformDX u) := by
  intro x y hy
  have hs := h.smooth.differentiableOn one_ne_zero ((t,x),y) ⟨⟨ht,trivial⟩,hy⟩
  have hd := hs.hasFDerivWithinAt.comp_hasDerivAt (t := GraphLevel.shape (Icc 0 T)
    (GraphLevel.bands ε)) x
    (((hasDerivAt_const x t).prodMk (hasDerivAt_id' x)).prodMk (hasDerivAt_const x y))
    (Eventually.of_forall (fun _ => ⟨⟨ht,trivial⟩,hy⟩))
  rw [Horizontal.bands_eq_domain] at hy
  let s : Time T := ⟨t,ht⟩
  let Y : domain ε := ⟨y,hy⟩
  have he := hd.unique (graph_horizontal u s x Y)
  rw [he, dxPath, norm_div,Real.norm_of_nonneg (C.pos _).le]
  refine div_le_div₀ (mul_nonneg C.dxCost_pos.le (norm_nonneg _)) ?_ (C.floor_pos _)
    ((C.floor_antitone (show C.clip t ≤ C.finish from (C.clip t).property.2)).trans
      (C.floor_le _))
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans ((value_le _ _ _).trans
    ((norm_component_le _ _ _ _).trans (dx_bound u x (C.clip t))))

end Clock

namespace Strip

variable (S : Strip T H l)

theorem continuous_chi : ContinuousOn (TimeChange.longitudinal S.F) (Icc 0 T) := by
  have hm : Continuous (fun t : Time T => S.M t) :=
    continuousOn_iff_continuous_domRestrict.mp S.continuous
  have he : Continuous (fun t : Time T => S.F.e t) :=
    continuousOn_iff_continuous_domRestrict.mp (show ContinuousOn S.F.e (Icc 0 T)
      from fun t ht => (S.F.de t ht).continuousWithinAt)
  exact continuousOn_iff_continuous_domRestrict.mpr
    (FrameExistence.dot_continuous he (hm.clm_apply he))

theorem frequency_regular : ContDiffOn ℝ 1 (TimeChange.freq S.f T S.F.g) (Icc 0 T) :=
  TimeChange.frequency_C1 S.time S.F.positive S.continuous_chi S.F.dg

variable {P : Profile α ε m} {hl : 1 ≤ l}
    {X : C(Time T, PreparedOld.Input α B l)} {u : S.Space α ε A hl m}
    (h : S.conclusion P A R b X u)
include h

theorem identity :
    GraphLevel.Identity (Icc 0 T) ε P.φ (TimeChange.freq S.f T S.F.g) (Clock.graphPath u)
      (P.physical (PacketBudget.radius α 20 l)) (S.profile P A u) := by
  unfold conclusion at h
  exact h.admissible.identity P.bump (uniqueDiffOn_Icc S.time) S.frequency_regular
    ((GraphLevel.GreenKernel.cutoff P.ρ _ P.measurable P.bound).strip P.lower P.upper)
    (Clock.uniformDX_nonneg u) (fun _ ht => Clock.horizontalBound h.admissible ht)

theorem initial : S.profile P A u 0 = fun z => Band.b P.φ z.2 := by
  unfold conclusion at h
  exact Clock.frozen P.bump P.small _ h.initial

theorem even {t : ℝ} (ht : t ∈ Icc 0 T) : Function.Even (S.profile P A u t) := by
  apply (S.identity h).even t ht
  unfold conclusion at h
  exact fun x y _ => h.odd ⟨t,ht⟩ (x,y)

end Strip

end GsqgSingular.SlowGraph
