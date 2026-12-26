/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphPhysical
public import GsqgSingular.SlowGraphReflection
public import GsqgSingular.SlowGraphEvolution

@[expose] public section

/-!
# Real odd graphs on the two closed bands

A pointwise condition after synthesis is closed in the weighted norm.
Restriction to the bands followed by zero extension gives a measurable
real representative on the plane. The representative is used solely in
the integrals that see the bands.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 820000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.SlowGraph.Clock
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {T ε : ℝ} {C : Clock T} {G : Grid} {m : ℕ}
    {u : C.Paths G (domain ε) m}

def RealOdd (u : C.Paths G (domain ε) m) : Prop :=
  ∀ t x (y : domain ε), (evaluation G C.weights m x t y u).im = 0 ∧
    evaluation G C.weights m (-x) t (reflect y) u = -evaluation G C.weights m x t y u

theorem RealOdd.zero : RealOdd (0 : C.Paths G (domain ε) m) := by
  intro t x y
  simp

theorem RealOdd.closed : IsClosed {u : C.Paths G (domain ε) m | RealOdd u} := by
  simp only [RealOdd, ofPred_forall, ofPred_and]
  refine isClosed_iInter fun t => isClosed_iInter fun x => isClosed_iInter fun y => ?_
  have h := (evaluation G C.weights m x t y).continuous
  exact (isClosed_eq (Complex.continuous_im.comp h) continuous_const).inter
    (isClosed_eq (evaluation G C.weights m (-x) t (reflect y)).continuous h.neg)

def plane (u : C.Paths G (domain ε) m) (t : Time T) : Field :=
  fun z => (value 0 (field u z.1 t) z.2).re

theorem plane_mem (u : C.Paths G (domain ε) m) (t : Time T)
    (x : ℝ) {y : ℝ} (hy : y ∈ domain ε) :
    plane u t (x,y) = (evaluation G C.weights m x t ⟨y,hy⟩ u).re := by
  rw [evaluation_eq]
  rfl

theorem plane_out (u : C.Paths G (domain ε) m) (t : Time T)
    (x : ℝ) {y : ℝ} (hy : y ∉ domain ε) :
    plane u t (x,y) = 0 := by
  simp [plane, value, Horizontal.Compactness.rep, hy]

theorem plane_measurable (u : C.Paths G (domain ε) m) (t : Time T) :
    Measurable (plane u t) := by
  classical
  let U : Set Point := univ ×ˢ domain ε
  have hs : MeasurableSet U := MeasurableSet.univ.prod (measurableSet_Icc.union measurableSet_Icc)
  have hc : ContinuousOn (plane u t) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have ha : Continuous (fun z : U => field u z.val.1 t) :=
      (continuous_field u).comp (continuous_subtypeVal.fst.prodMk continuous_const)
    have hb : Continuous (fun z : U => (⟨z.val.2,z.property.2⟩ : domain ε)) :=
      continuous_subtypeVal.snd.subtype_mk _
    have h := Complex.continuous_re.comp
      (((component (domain ε) m 0).continuous.comp ha).eval hb)
    refine h.congr fun z => ?_
    exact congrArg Complex.re (Horizontal.Compactness.rep_of_mem _ z.property.2).symm
  have he : plane u t = U.piecewise (plane u t) (fun _ => 0) := by
    funext z
    by_cases hz : z.2 ∈ domain ε
    · exact (piecewise_eq_of_mem _ _ _ (show z ∈ U from ⟨trivial,hz⟩)).symm
    · rw [piecewise_eq_of_notMem _ _ _ (show z ∉ U from fun h => hz h.2)]
      exact plane_out u t _ hz
  rw [he]
  exact hc.measurable_piecewise continuousOn_const hs


theorem RealOdd.represents (h : RealOdd u) (t : Time T) : Represents u t (plane u t) := by
  rintro ⟨x,y⟩ hy
  change y ∈ domain ε at hy
  change value 0 (synth G ∞ C.weights (domain ε) m x t u) y = _
  rw [plane_mem u t x hy, ← evaluation_eq u t x ⟨y,hy⟩]
  exact Complex.ext rfl (h t x ⟨y,hy⟩).1

theorem RealOdd.plane_odd (h : RealOdd u) (t : Time T) :
    Function.Odd (plane u t) := by
  rintro ⟨x,y⟩
  change plane u t (-x,-y) = -plane u t (x,y)
  by_cases hy : y ∈ domain ε
  · rw [plane_mem u t (-x) (reflect_mem hy), plane_mem u t x hy]
    exact congrArg Complex.re (h t x ⟨y,hy⟩).2
  · have hy' : -y ∉ domain ε := fun hn => hy (by simpa using reflect_mem hn)
    rw [plane_out u t _ hy', plane_out u t _ hy, neg_zero]

theorem plane_bound (u : C.Paths G (domain ε) m) (t : Time T) (z : Point) :
    |plane u t z| ≤ ‖u‖ :=
  (Complex.abs_re_le_norm _).trans ((value_le 0 _ _).trans
    ((norm_component_le _ _ _ _).trans (field_bound u z.1 t)))

end GsqgSingular.SlowGraph.Clock
