/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.ClockBasic
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

/-!
# Joint continuous dependence of clocked gSQG histories

All trial data are allowed. Near a given datum and clock reading, a common
physical interval suffices. Expansion of the clock at nearby data only has
to be combined with continuity of its integral at one fixed physical time.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace GsqgSingular.Clock
open SmoothStability

variable {α b s t T : ℝ} (hα : 1 < α) (hu : α ≤ 2) (B : ℝ)

include hα hu in
/-- Fixed physical times persist locally, even when the reference datum
has an infinite lifespan. -/
theorem eventually_mem {f : Smooth} (hs : s ∈ times α f) :
    ∀ᶠ g : Smooth in 𝓝 f, s ∈ times α g := by
  filter_upwards [lowerSemicontinuous_lifetime hα hu f _ hs.2] with g hg
  exact ⟨hs.1, hg⟩

theorem continuousAt_elapsed {f : Smooth} (hs : s ∈ times α f) :
    ContinuousAt (fun g => elapsed hα hu B g s) f := by
  obtain ⟨b, hb, hsb⟩ := later hα hu hs
  have hf : f ∈ domain α b := ⟨_, _, solves hα hu hb (hs.1.trans_lt hsb)⟩
  let F (g : domain α b) (r : ℝ) := factor B (trajectory g (projIcc 0 b hb.1 r)).val
  have hc : Continuous (Function.uncurry F) :=
    (continuous_factor B).comp ((continuous_trajectory hα hu b).comp
      (continuous_fst.prodMk ((continuous_projIcc (h := hb.1)).comp continuous_snd)))
  refine ContinuousOn.continuousAt ?_ ((domain_isOpen hα hu b).mem_nhds hf)
  rw [continuousOn_iff_continuous_domRestrict]
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc 0 s).congr fun g => ?_
  change (∫ r in (0:ℝ)..s, F g r) = elapsed hα hu B g.val s
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hs.1]
  intro r hr
  have hrb : r ∈ Icc 0 b := ⟨hr.1, hr.2.trans hsb.le⟩
  dsimp only [F]
  rw [projIcc_of_mem hb.1 hrb]
  exact congrArg (factor B) (((maximal hα hu g.val).unique b _ _
    (SmoothStability.solves g)).1 hrb)

/-- Continuity in the full smooth topology and in the clock reading. -/
theorem continuous_sigma :
    Continuous (fun p : Smooth × ℝ => sigma hα hu B p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => Metric.continuousAt_iff'.mpr fun ε hε => ?_
  let s := sigma hα hu B p.1 p.2
  have hs : s ∈ times α p.1 := sigma_mem hα hu B p.1 p.2
  have hv : ∀ᶠ q : Smooth × ℝ in 𝓝 p, s ∈ times α q.1 :=
    continuous_fst.continuousAt.eventually (eventually_mem hα hu hs)
  have hc : ContinuousAt (fun q : Smooth × ℝ => elapsed hα hu B q.1 s) p :=
    (continuousAt_elapsed hα hu B hs).comp continuous_fst.continuousAt
  have hm : ContinuousAt (fun q : Smooth × ℝ => max 0 q.2) p :=
    (continuous_const.max continuous_snd).continuousAt
  have hp : dist (max 0 p.2) (elapsed hα hu B p.1 s) < ε := by
    rw [show elapsed hα hu B p.1 s = _ from elapsed_sigma_max hα hu B p.1 p.2, dist_self]
    exact hε
  have hd : ∀ᶠ q : Smooth × ℝ in 𝓝 p, dist (max 0 q.2) (elapsed hα hu B q.1 s) < ε :=
    (hm.dist hc).eventually (gt_mem_nhds hp)
  filter_upwards [hv, hd] with q hq hdist
  refine (dist_le hα hu B (sigma_mem hα hu B q.1 q.2) hq).trans_lt ?_
  rw [elapsed_sigma_max]
  exact hdist

/-- One true interval works for all readings up to a fixed horizon and
all data in a neighbourhood of the given datum. -/
theorem local_window (f : Smooth) (T : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ g : Smooth in 𝓝 f, g ∈ domain α b ∧
      ∀ t ∈ Icc 0 T, sigma hα hu B g t < b := by
  have hs := sigma_mem hα hu B f T
  obtain ⟨b, hb, hsb⟩ := later hα hu hs
  have hb₀ := hs.1.trans_lt hsb
  have hf : f ∈ domain α b := ⟨_, _, solves hα hu hb hb₀⟩
  have hc : Continuous (fun g : Smooth => sigma hα hu B g T) :=
    Continuous.uncurry_right (f := sigma hα hu B) T (continuous_sigma hα hu B)
  refine ⟨b, hb₀, ?_⟩
  filter_upwards [(domain_isOpen hα hu b).mem_nhds hf,
      hc.continuousAt.eventually (gt_mem_nhds hsb)] with g hg hgb
  exact ⟨hg, fun t ht => ((sigma_strictMonoOn hα hu B g).monotoneOn
    ht.1 (ht.1.trans ht.2) ht.2).trans_lt hgb⟩

/-- The transported scalar, at a valid physical time for every reading. -/
def state (f : Smooth) (t : ℝ) : Smooth :=
  ⟨path hα hu f (sigma hα hu B f t), slice hα hu (sigma_mem hα hu B f t)⟩

theorem state_eq {f : Smooth} {θ : Path} {u : Velocity}
    (h : Solves α f.val b θ u) (ht : sigma hα hu B f t ≤ b) :
    (state hα hu B f t).val = θ (sigma hα hu B f t) :=
  (((maximal hα hu f).unique b θ u h).1 ⟨(sigma_mem hα hu B f t).1, ht⟩).symm

private theorem smooth_ext {f g : Smooth} (h : f.val = g.val) : f = g := by
  cases f
  cases g
  cases h
  rfl

theorem state_trajectory (g : domain α b) (ht : sigma hα hu B g.val t ≤ b) :
    state hα hu B g.val t = trajectory g
      ⟨sigma hα hu B g.val t, (sigma_mem hα hu B g.val t).1, ht⟩ :=
  smooth_ext (state_eq hα hu B (SmoothStability.solves g) ht)

theorem state_initial (f : Smooth) : state hα hu B f 0 = f := by
  obtain ⟨b, hb, hb₀⟩ := later hα hu (zero_mem hα hu f)
  have h := solves hα hu hb hb₀
  refine smooth_ext ?_
  change path hα hu f (sigma hα hu B f 0) = f.val
  rw [sigma_zero, h.initial]

/-- A history may be constructed on separate physical survival domains.
Compatibility only has to hold at the selected true time, so the same
lemma applies to histories valued in spaces of spatial maps. -/
theorem continuous_lift {Y : Type*} [TopologicalSpace Y] (H : Smooth → ℝ → Y)
    (h : ∀ b : ℝ, 0 < b → ∃ W : C(domain α b × Icc (0:ℝ) b, Y),
      ∀ (g : domain α b) (t : ℝ) (ht : sigma hα hu B g.val t ≤ b),
        W (g, ⟨sigma hα hu B g.val t, (sigma_mem hα hu B g.val t).1, ht⟩) = H g.val t) :
    Continuous (fun p : Smooth × ℝ => H p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  obtain ⟨b, hb, hsb⟩ := later hα hu (sigma_mem hα hu B p.1 p.2)
  let A := {q : Smooth × ℝ | q.1 ∈ domain α b ∧ sigma hα hu B q.1 q.2 < b}
  have ho : IsOpen A := ((domain_isOpen hα hu b).preimage continuous_fst).inter
    (isOpen_lt (continuous_sigma hα hu B) continuous_const)
  have hp : p ∈ A :=
    ⟨⟨_, _, solves hα hu hb ((sigma_mem hα hu B p.1 p.2).1.trans_lt hsb)⟩, hsb⟩
  let F (q : A) : domain α b := ⟨q.val.1, q.property.1⟩
  let G (q : A) : Icc (0:ℝ) b := ⟨sigma hα hu B q.val.1 q.val.2,
    (sigma_mem hα hu B q.val.1 q.val.2).1, q.property.2.le⟩
  have hF : Continuous F :=
    (continuous_fst.comp continuous_subtypeVal).subtype_mk fun q => q.property.1
  have hG : Continuous G :=
    ((continuous_sigma hα hu B).comp continuous_subtypeVal).subtype_mk fun q => (G q).property
  refine ContinuousOn.continuousAt ?_ (ho.mem_nhds hp)
  rw [continuousOn_iff_continuous_domRestrict]
  obtain ⟨W, hw⟩ := h b ((sigma_mem hα hu B p.1 p.2).1.trans_lt hsb)
  exact (W.continuous.comp (hF.prodMk hG)).congr fun q => hw (F q) q.val.2 q.property.2.le

theorem continuous_state :
    Continuous (fun p : Smooth × ℝ => state hα hu B p.1 p.2) := by
  refine continuous_lift hα hu B (state hα hu B) fun b _ =>
    ⟨⟨_, continuous_trajectory hα hu b⟩, fun g t ht => ?_⟩
  exact (state_trajectory hα hu B g ht).symm

/-- Physical velocity at the same true time, without multiplication by the
derivative of the inverse clock. -/
def vector (f : Smooth) (t : ℝ) : Smooth × Smooth := SmoothStability.drift hu (state hα hu B f t)

theorem continuous_vector :
    Continuous (fun p : Smooth × ℝ => vector hα hu B p.1 p.2) :=
  (continuous_drift hu).comp (continuous_state hα hu B)

theorem vector_eq {f : Smooth} {θ : Path} {u : Velocity}
    (h : Solves α f.val b θ u) (ht : sigma hα hu B f t ≤ b) (x : Point) :
    ((vector hα hu B f t).1.val x, (vector hα hu B f t).2.val x) =
      u (sigma hα hu B f t) x := by
  let g : domain α b := ⟨f, θ, u, h⟩
  let a : Icc (0:ℝ) b := ⟨sigma hα hu B f t, (sigma_mem hα hu B f t).1, ht⟩
  have he : state hα hu B f t = trajectory g a := state_trajectory hα hu B g ht
  unfold vector
  rw [he]
  exact velocityFlow_eq hα hu g h a x

/-- All histories below are defined on the entire prescribed interval. The
compact-open topology gives uniform-in-time convergence of every spatial jet. -/
def reading (T : ℝ) : C(Smooth, C(Icc (0:ℝ) T, ℝ)) :=
  ContinuousMap.curry ⟨_, (continuous_sigma hα hu B).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))⟩

def scalarHistory (T : ℝ) : C(Smooth, C(Icc (0:ℝ) T, Smooth)) :=
  ContinuousMap.curry ⟨_, (continuous_state hα hu B).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))⟩

def velocityHistory (T : ℝ) : C(Smooth, C(Icc (0:ℝ) T, Smooth × Smooth)) :=
  ContinuousMap.curry ⟨_, (continuous_vector hα hu B).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))⟩

theorem histories_eq (f : Smooth) (T : ℝ) (t : Icc (0:ℝ) T) :
    reading hα hu B T f t ∈ times α f ∧
    (scalarHistory hα hu B T f t).val = path hα hu f (reading hα hu B T f t) ∧
    ∀ x, ((velocityHistory hα hu B T f t).1.val x, (velocityHistory hα hu B T f t).2.val x) =
      wind hα hu f (reading hα hu B T f t) x := by
  have hs := sigma_mem hα hu B f t
  obtain ⟨b, hb, hsb⟩ := later hα hu hs
  exact ⟨hs, rfl, vector_eq hα hu B (solves hα hu hb (hs.1.trans_lt hsb)) hsb.le⟩

end GsqgSingular.Clock
