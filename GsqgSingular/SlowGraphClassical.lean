/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphBracket
public import GsqgSingular.GraphLevelJoint

@[expose] public section

/-!
# Joint C¹ regularity and the two profile bounds

The time and horizontal derivatives are computed without extending the
vertical jets through the gap between the bands.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.SlowGraph.Clock
open Causal Horizontal Horizontal.Capped Horizontal.VerticalJet
open GraphLevel (Event shape bands signedDensity Admissible)

variable {T ε r : ℝ} {C : Clock T} {G : Grid} {m : ℕ}
    {F u : C.Paths G (domain ε) m}
    {P : C.Paths G (domain ε) m → C.Paths G (domain ε) m}

def sampleJet (C : Clock T) (J : ℝ → Time T → Jet (domain ε) m) (i : ℕ)
    (p : Event) := (value i (J p.1.2 (C.clip p.1.1)) p.2).re

theorem sample_continuous (C : Clock T) {J : ℝ → Time T → Jet (domain ε) m}
    (h : Continuous (fun p : ℝ × Time T => J p.1 p.2)) (i : ℕ) :
    ContinuousOn (sampleJet C J i) (shape (Icc 0 T) (domain ε)) := by
  have hf : Continuous (fun p : Event => J p.1.2 (C.clip p.1.1)) :=
    h.comp (continuous_fst.snd.prodMk (C.clip.continuous.comp continuous_fst.fst))
  intro p hp
  have hy : Tendsto Prod.snd (𝓝[shape (Icc 0 T) (domain ε)] p) (𝓝[domain ε] p.2) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin mapsTo_snd_prod
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (value_tendsto i hf.continuousWithinAt.tendsto hy hp.2)

theorem sample_zero (C : Clock T) (J : ℝ → Time T → Jet (domain ε) m)
    (t : Time T) (x : ℝ) (y : domain ε) :
    sampleJet C J 0 ((t,x),y) = (coordCLM (domain ε) m 0 y (J x t)).re := by
  simp only [sampleJet,clip_val,value,Horizontal.Compactness.rep_of_mem _ y.property,
    component_eq _ _ (Nat.zero_le m)]
  rfl

def dxPath (u : C.Paths G (domain ε) m) (p : Event) :=
  sampleJet C (dx u) 0 p / C.scale (C.clip p.1.1)

theorem dxPath_continuous (u : C.Paths G (domain ε) m) :
    ContinuousOn (dxPath u) (shape (Icc 0 T) (domain ε)) :=
  (C.sample_continuous (J := dx u) (continuous_dx u) 0).div
    ((C.scale.continuous.comp (C.clip.continuous.comp continuous_fst.fst)).continuousOn)
    (fun _ _ => (C.pos _).ne')

theorem graph_vertical (u : C.Paths G (domain ε) m)
    (he : 0 < ε) (hu : ε ≤ 1/10) (hm : 0 < m) (t x y : ℝ) (hy : y ∈ domain ε) :
    HasDerivWithinAt (fun v => graphPath u ((t,x),v))
      (sampleJet C (field u) 1 ((t,x),y)) (domain ε) y :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt y
    (deriv_component _ _ (domain_geometry he hu).1 (field u x (C.clip t)) hm hy)


theorem graph_horizontal (u : C.Paths G (domain ε) m) (t : Time T) (x : ℝ) (y : domain ε) :
    HasDerivAt (fun z => graphPath u ((t,z),y)) (dxPath u ((t,x),y)) x := by
  have hd := eval_dx u t (x/C.scale t) y
  rw [mul_div_cancel₀ _ (C.pos t).ne'] at hd
  have he (z : ℝ) : graphPath u ((t,z),y) =
      (evaluation G C.weights m z t y u).re := by
    change plane u (C.clip t) (z,y) = _
    rw [clip_val]
    exact plane_mem u t z y.property
  simp_rw [he]
  rw [dxPath, sample_zero]
  change HasDerivAt _ (_ / C.scale (C.clip t)) _
  rw [clip_val]
  exact unscale_deriv (C.pos t) (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hd)

namespace Solves
variable (h : Solves F P r u)
include h

theorem graph_time (t : Time T) (x : ℝ) (y : domain ε) :
    HasDerivWithinAt (fun s => graphPath u ((s,x),y))
      (sampleJet C (field F) 0 ((t,x),y) + sampleJet C (dx (P u)) 0 ((t,x),y))
      (Icc 0 T) t.val := by
  have hd := eval_dt F u P x t y
  have he : step F P u = u := h.equation.symm
  rw [he] at hd
  rw [sample_zero, sample_zero]
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt _ hd).congr_of_mem
    (fun s _ => ?_) t.property
  exact plane_mem u (C.clip s) x y.property

theorem classical (he : 0 < ε) (hu : ε ≤ 1/10) (hm : 0 < m) :
    ContDiffOn ℝ 1 (graphPath u) (shape (Icc 0 T) (bands ε)) := by
  rw [bands_eq_domain]
  refine GraphLevel.contDiffOn_event (uniqueDiffOn_Icc C.time) (convex_Icc _ _)
    (domain_geometry he hu).2
    ((C.sample_continuous (J := field F) (continuous_field F) 0).add
      (C.sample_continuous (J := dx (P u)) (continuous_dx (P u)) 0))
    (dxPath_continuous u)
    (C.sample_continuous (J := field u) (continuous_field u) 1)
    (fun t ht x y hy => h.graph_time ⟨t,ht⟩ x ⟨y,hy⟩)
    (fun t ht x y hy => graph_horizontal u ⟨t,ht⟩ x ⟨y,hy⟩)
    (fun t _ => graph_vertical u he hu hm t)


theorem graph_small (he : 0 < ε) (hu : ε ≤ 1/10) (hm : 0 < m)
    (hr : r ≤ 1/32) (p : Event) (hp : p ∈ shape (Icc 0 T) (bands ε)) :
    |graphPath u p| + ‖fderivWithin ℝ (graphPath u) (shape (Icc 0 T) (bands ε))
      p ((0,0),1)‖ ≤ 1/16 := by
  have hz := (h.classical he hu hm).differentiableOn one_ne_zero p hp
  rcases p with ⟨⟨t,x⟩,y⟩
  have hy : y ∈ domain ε := (bands_eq_domain ε) ▸ (show y ∈ bands ε from hp.2)
  have hv := graph_vertical u he hu hm t x y hy
  rw [bands_eq_domain] at hz ⊢
  have hd : HasDerivWithinAt (fun v => graphPath u ((t,x),v))
      (fderivWithin ℝ (graphPath u) (shape (Icc 0 T) (domain ε)) ((t,x),y) ((0,0),1))
      (domain ε) y :=
    hz.hasFDerivWithinAt.comp_hasDerivWithinAt (t := shape (Icc 0 T) (domain ε)) y
      (((hasDerivAt_const y ((t,x) : ℝ × ℝ)).prodMk (hasDerivAt_id' y)).hasDerivWithinAt)
      (fun _ hv => ⟨hp.1,hv⟩)
  have hy' := (domain_geometry he hu).2 y hy
  rw [← hd.derivWithin hy', hv.derivWithin hy']
  have hb : ‖u‖ ≤ 1/32 := h.small.trans hr
  have hvb : ‖sampleJet C (field u) 1 ((t,x),y)‖ ≤ ‖u‖ := by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((value_le _ _ _).trans
      ((norm_component_le _ _ _ _).trans (field_bound u x (C.clip t))))
  exact (add_le_add ((plane_bound u (C.clip t) (x,y)).trans hb) (hvb.trans hb)).trans
    (by norm_num)

theorem admissible {φ : ℝ → ℝ} (hφ : Band.Bump ε φ)
    (he : 0 < ε) (hu : ε ≤ 1/10) (hm : 0 < m) (hr : r ≤ 1/32) :
    Admissible ε (Icc 0 T) (signedDensity φ) (graphPath u) :=
  GraphLevel.admissible_of_bump hφ he hu (h.classical he hu hm) (h.graph_small he hu hm hr)

end Solves
end GsqgSingular.SlowGraph.Clock
