/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileFixed
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section

/-!
# Continuity of the regularized assignment in the data

Time has a common interval after rescaling. The velocity is allowed to
grow linearly in space and need only depend jointly continuously on the
parameters. The Banach iteration converges uniformly at the fixed scale.
-/

noncomputable section
open Set Filter Real
open scoped Topology NNReal ContDiff

namespace GsqgSingular.EarlyProfile

variable {S : ℝ} {K N J G : ℝ≥0} {ξ : ℝ → ℝ} {k : Point → Point}
  {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
  {d : P → Input}

/-- Pointwise joint continuity, with no norm on the space of drifts. -/
structure Family (S : ℝ) (d : P → Input) : Prop where
  drift : Continuous (fun z : (P × Icc 0 S) × Point => (d z.1.1).V z.1.2 z.2)
  amp : Continuous (fun z : P × Icc 0 S => (d z.1).ν z.2)
  background : Continuous (fun z : (P × Icc 0 S) × Point => (d z.1.1).Wb z.1.2 z.2)
  terminal : Continuous (fun z : P × Point => (d z.1).g z.2)

omit [FirstCountableTopology P] in
theorem decode_continuous (σ : ℝ) (hS : P → 0 ≤ S) {f : P → Trial S}
    (hf : Continuous (fun z : (P × Icc 0 S) × Point => f z.1.1 (z.1.2,z.2))) :
    Continuous (fun z : (P × Icc 0 S) × Point => decode (hS z.1.1) σ (f z.1.1) z.1.2 z.2) := by
  simp only [decode_apply]
  have he : Continuous (fun z : (P × Icc 0 S) × Point => exp (σ * (S-z.1.2))) :=
    (continuous_const.mul (continuous_const.sub continuous_fst.snd.subtypeVal)).rexp
  exact ((continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))).comp (he.mul hf)).subtypeVal

namespace Family
variable (h : ∀ p, Bounds S K N J G ξ k (d p))

include h in
theorem velocity_jets (hd : Family S d) {W : P → Path}
    (hW : ∀ p, Admissible S (W p))
    (hw : Continuous (fun z : (P × Icc 0 S) × Point => W z.1.1 z.1.2 z.2)) :
    Families 0 S (fun p => velocity (d p).V (d p).ν ξ k (d p).Wb (W p)) := by
  apply CJets.of_continuous
  rcases isEmpty_or_nonempty P with hp|hp
  · exact continuous_iff_continuousAt.mpr fun z => isEmptyElim z.1.1
  let p := Classical.choice hp
  have hc := smear_continuous (h p).kernel.continuous (h p).support
    (u := fun y : P × Icc 0 S => W y.1 y.2 - (d y.1).Wb y.2) (hw.sub hd.background)
    (fun y => (hW y.1).diff_le (h y.1).background y.2.property)
  exact hd.drift.add (((hd.amp.comp continuous_fst).mul
    ((h p).cutoff.continuous.comp continuous_snd.fst)).smul hc)

theorem step_continuous (hd : Family S d) {f : P → Trial S}
    (hf : Continuous (fun z : (P × Icc 0 S) × Point => f z.1.1 (z.1.2,z.2))) :
    Continuous (fun z : (P × Icc 0 S) × Point => (h z.1.1).step (f z.1.1) z.1.2 z.2) := by
  let σ := weight S K N J G k
  let W (p : P) := decode (h p).time σ (f p)
  let v (p : P) := velocity (d p).V (d p).ν ξ k (d p).Wb (W p)
  have hw (p : P) : Admissible S (W p) := decode_admissible _ _ _
  have hv (p : P) : Drift S (rate K N J k) (v p) := (h p).velocity_drift (hw p)
  have hc : Families 0 S v :=
    hd.velocity_jets h hw (decode_continuous σ (fun p => (h p).time) hf)
  let e (y : P × Icc 0 S) : Icc 0 S := ⟨S,right_mem_Icc.mpr (h y.1).time⟩
  have he : Continuous e := continuous_const.subtype_mk _
  have hu : Families 0 S (fun y : P × Icc 0 S => v y.1) :=
    hc.reindex (continuous_fst.fst.prodMk continuous_snd)
  have hx := Drift.jets_path (fun y => hv y.1) hu continuous_snd he
  have hg := hd.terminal.comp (continuous_fst.fst.prodMk hx.continuous)
  refine hg.congr ?_
  rintro ⟨⟨p,s⟩,x⟩
  exact ((hv p).pull_apply (h p).time (d p).g s.property x).symm

theorem iterates_continuous (hd : Family S d) (n : ℕ) :
    Continuous (fun z : (P × Icc 0 S) × Point =>
      ((h z.1.1).iterateMap^[n] (0 : Trial S)) (z.1.2,z.2)) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have hc := hd.step_continuous h (f := fun p => (h p).iterateMap^[n] 0) ih
    have he : Continuous (fun z : (P × Icc 0 S) × Point =>
        exp (-(weight S K N J G k * (S-z.1.2)))) :=
      (continuous_const.mul (continuous_const.sub continuous_fst.snd.subtypeVal)).neg.rexp
    exact he.mul hc

end Family

theorem Bounds.iterate_bound {d : Input} (h : Bounds S K N J G ξ k d) (n : ℕ) :
    dist (h.iterateMap^[n] (0 : Trial S)) h.weighted ≤ (1 / 2 : ℝ)^n := by
  have hw : ‖h.weighted‖ ≤ 1 := by
    have he : h.iterateMap h.weighted = h.weighted := h.contracting.fixedPoint_isFixedPt
    rw [← he]
    exact norm_encode _ (weight_pos S K N J G k).le (h.step_admissible h.weighted)
  have hfix : h.iterateMap^[n] h.weighted = h.weighted :=
    h.contracting.fixedPoint_isFixedPt.iterate n
  have hh := (h.contracting.toLipschitzWith.iterate n).dist_le_mul 0 h.weighted
  rw [hfix, dist_zero_left, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hh
  exact hh.trans (mul_le_of_le_one_right (by positivity) hw)

namespace Family
variable (h : ∀ p, Bounds S K N J G ξ k (d p))

omit [TopologicalSpace P] [FirstCountableTopology P] in
theorem uniform :
    TendstoUniformly
      (fun n (z : (P × Icc 0 S) × Point) => ((h z.1.1).iterateMap^[n] (0 : Trial S)) (z.1.2,z.2))
      (fun z => (h z.1.1).weighted (z.1.2,z.2)) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  rintro ⟨⟨p,s⟩,x⟩
  rw [dist_comm]
  exact (BoundedContinuousFunction.dist_coe_le_dist (s,x)).trans_lt
    (((h p).iterate_bound n).trans_lt hn)

theorem profile_continuous (hd : Family S d) :
    Continuous (fun z : (P × Icc 0 S) × Point => (h z.1.1).profile z.1.2 z.2) :=
  decode_continuous (weight S K N J G k) (fun p => (h p).time)
    (f := fun p => (h p).weighted) ((uniform h).continuous
      (Eventually.of_forall (hd.iterates_continuous h)).frequently)

end Family

end GsqgSingular.EarlyProfile

