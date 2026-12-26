/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.StrictPeakScale
public import GsqgSingular.FlowTorus

@[expose] public section

/-!
# The forward map for a bounded speed up to the terminal time

The map at the terminal time is the uniform limit of the genuinely
transported labels on the entire plane. The strict maximum controls
a single fiber without a backward uniqueness assumption.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace GsqgSingular.Causal.Observed.EndMap

open TorusFlow StrictPeak

variable {α P M s t : ℝ} {f z : Field} {χ : Path} {v : Velocity} {A B : ℝ → ℝ}
  (o : Outcome α P f χ v z M A B)

include o in
theorem solved (ht : t ∈ Ioo 0 P) : Solves α f t χ v :=
  o.maximal.solves t ht.1 (((ENNReal.ofReal_lt_ofReal_iff o.blowup.2.1).mpr ht.2).trans_eq
    o.blowup.2.2.1.symm)

/-- The function outside the time interval is immaterial. -/
def run (t : ℝ) : Point → Point :=
  if h : t ∈ Ioo 0 P then
    let k := of_solves (solved o h)
    flow k (TorusFlow.start k) ⟨t,right_mem_Icc.mpr h.1.le⟩
  else id

theorem run_eq (ht : t ∈ Ioo 0 P) (hs : s ∈ Icc 0 t) (x : Point) :
    run o s x = tracePath (of_solves (solved o ht))
      (TorusFlow.start (of_solves (solved o ht))) x s := by
  let h := of_solves (solved o ht)
  rcases hs.1.eq_or_lt with hs'|hs'
  · subst s
    rw [run,dite_eq_right (show (0:ℝ) ∉ Ioo 0 P from fun h => lt_irrefl _ h.1)]
    exact (trace_start h (TorusFlow.start h) x).symm
  have hsp : s ∈ Ioo 0 P := ⟨hs',hs.2.trans_lt ht.2⟩
  let k := of_solves (solved o hsp)
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
  have hX : Trajectory s v (tracePath h (TorusFlow.start h) x) :=
    fun r hr => (trace_solves h (TorusFlow.start h) x r (hsub hr)).mono hsub
  rw [run,dite_eq_left hsp]
  exact trajectory_unique k (left_mem_Icc.mpr hs'.le)
    (trace_solves k (TorusFlow.start k) x) hX
    ((trace_start k (TorusFlow.start k) x).trans (trace_start h (TorusFlow.start h) x).symm)
    (right_mem_Icc.mpr hs'.le)

theorem run_lip (hs : s ∈ Ico 0 P) (ht : t ∈ Ico 0 P) (x : Point) :
    dist (run o t x) (run o s x) ≤ M * ‖t-s‖ := by
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt hs.2 ht.2)
  have hsr : s ∈ Icc 0 r := ⟨hs.1,(le_max_left _ _).trans hr.le⟩
  have htr : t ∈ Icc 0 r := ⟨ht.1,(le_max_right _ _).trans hr.le⟩
  have hrp : r ∈ Ioo 0 P := ⟨hs.1.trans_lt ((le_max_left _ _).trans_lt hr),hr'⟩
  let h := of_solves (solved o hrp)
  rw [run_eq o hrp htr,run_eq o hrp hsr,dist_eq_norm]
  exact (convex_Icc (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := tracePath h (TorusFlow.start h) x)
    (f' := fun a => v a (tracePath h (TorusFlow.start h) x a))
    (trace_solves h (TorusFlow.start h) x)
    (fun a ha => o.velocity.2.2.2.2.1 a (Icc_subset_Icc_right hr'.le ha) _)
    hsr htr

theorem run_limit (x : Point) : ∃ y, Tendsto (fun t => run o t x) (𝓝[<] P) (𝓝 y) := by
  let L := (𝓝[<] P) ×ˢ (𝓝[<] P)
  have h₁ : Tendsto Prod.fst L (𝓝 P) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have h₂ : Tendsto Prod.snd L (𝓝 P) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hz : Tendsto (fun p : ℝ × ℝ => M * ‖p.1-p.2‖) L (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using
      (tendsto_const_nhds (x := M)).mul (h₁.sub h₂).norm
  have hm : ∀ᶠ t in 𝓝[<] P, t ∈ Ico 0 P := Ico_mem_nhdsLT o.blowup.2.1
  refine cauchy_map_iff_exists_tendsto.mp (cauchy_map_iff'.mpr
    (tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [tendsto_fst.eventually hm,tendsto_snd.eventually hm] with p hp hq
  exact run_lip o hq hp x

def exitMap (x : Point) : Point := (run_limit o x).choose

theorem run_tendsto (x : Point) :
    Tendsto (fun t => run o t x) (𝓝[<] P) (𝓝 (exitMap o x)) :=
  (run_limit o x).choose_spec

theorem exit_dist (hs : s ∈ Ico 0 P) (x : Point) :
    dist (exitMap o x) (run o s x) ≤ M * (P-s) := by
  rw [← abs_of_pos (sub_pos.mpr hs.2),← Real.norm_eq_abs]
  have ht : Tendsto id (𝓝[<] P) (𝓝 P) := nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto ((run_tendsto o x).dist tendsto_const_nhds)
    (tendsto_const_nhds.mul (ht.sub tendsto_const_nhds).norm) ?_
  filter_upwards [Ico_mem_nhdsLT o.blowup.2.1] with t h
  exact run_lip o hs h x

theorem run_uniform : TendstoUniformly (run o) (exitMap o) (𝓝[<] P) := by
  have ht : Tendsto id (𝓝[<] P) (𝓝 P) := nhdsWithin_le_nhds
  have hm : Tendsto (fun t => M * (P-t)) (𝓝[<] P) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul ((tendsto_const_nhds (x := P)).sub ht)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Ico_mem_nhdsLT o.blowup.2.1,hm.eventually (gt_mem_nhds hε)] with t ht he
  exact fun x => (exit_dist o ht x).trans_lt he

theorem exit_continuous : Continuous (exitMap o) := by
  apply (run_uniform o).continuous
  apply Eventually.frequently
  filter_upwards [Ioo_mem_nhdsLT o.blowup.2.1] with t ht
  rw [run,dite_eq_left ht]
  exact (FlowSmooth.flow_smooth (of_solves (solved o ht)) (solved o ht).velocitySmooth _ _).continuous

theorem exit_lattice (x : Point) (n : Mode) :
    exitMap o (x + lattice n) = exitMap o x + lattice n := by
  refine tendsto_nhds_unique (run_tendsto o (x+lattice n))
    (((run_tendsto o x).add tendsto_const_nhds).congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT o.blowup.2.1] with t ht
  rw [run,dite_eq_left ht]
  exact (flow_lattice _ _ _ x n).symm

theorem exit_odd : Function.Odd (exitMap o) := by
  intro x
  refine tendsto_nhds_unique (run_tendsto o (-x)) ((run_tendsto o x).neg.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT o.blowup.2.1] with t ht
  rw [run,dite_eq_left ht]
  exact (flow_odd _ _ _ (fun r hr => (o.symmetry r (Icc_subset_Icc_right ht.2.le hr)).2) x).symm

theorem exit_zero : exitMap o 0 = 0 := by
  have h := exit_odd o 0
  rw [neg_zero] at h
  ext
  · have h₁ := congrArg Prod.fst h
    simp only [Prod.fst_neg] at h₁
    change (exitMap o 0).1 = 0
    linarith
  have h₂ := congrArg Prod.snd h
  simp only [Prod.snd_neg] at h₂
  change (exitMap o 0).2 = 0
  linarith

theorem exit_transport (x : Point) : z (exitMap o x) = f x := by
  refine tendsto_nhds_unique (o.trace.tendsto_comp o.regular.continuous.continuousAt
    (run_tendsto o x)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT o.blowup.2.1] with t ht
  let k := of_solves (solved o ht)
  have h := flow_transport (solved o ht) (TorusFlow.start k) ⟨t,right_mem_Icc.mpr ht.1.le⟩ x
  rw [run,dite_eq_left ht]
  exact (congrFun (solved o ht).initial x).symm.trans h.symm

theorem exit_fiber {x : Point} (h : exitMap o x = 0) : x = 0 := by
  have he := exit_transport o x
  rw [h,o.terminal_value] at he
  obtain ⟨n,rfl⟩ := (o.peak.eq_iff o.blowup.1.regular.2 x).mp he.symm
  have hl := exit_lattice o 0 n
  rw [zero_add,h,exit_zero,zero_add] at hl
  exact hl.symm

end GsqgSingular.Causal.Observed.EndMap
