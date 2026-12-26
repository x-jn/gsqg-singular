/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileJets
public import GsqgSingular.GraphLevelIdentity
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Joint continuity of the spatial derivatives

No higher time regularity is needed. A uniform bound one spatial order
above the requested order suffices, on the whole plane.
-/

noncomputable section
open Set Metric Filter ContinuousLinearMap
open scoped ContDiff Topology
namespace GsqgSingular.LateProfile
open GraphLevel GraphLevel.Estimates EarlyProfile

variable {P : Type*} [TopologicalSpace P] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : ℕ} {B : ℝ} {f : P → Point → F}

theorem unit_quotient {g : Point → F}
    (hg : ContDiff ℝ 2 g) (hB : 0 ≤ B) (hb : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ B)
    {v : Point} (hv : ‖v‖ = 1) {h : ℝ} (hh : 0 < h) (x : Point) :
    dist (fderiv ℝ g x v) (h⁻¹ • (g (x + h • v) - g x)) ≤ B*h := by
  have hd := (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hf (z : Point) : ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ B := by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact hb z
  have hball (z : Point) (hz : z ∈ closedBall x h) :
      ‖fderiv ℝ g z - fderiv ℝ g x‖ ≤ B*h := by
    rw [mem_closedBall,dist_eq_norm] at hz
    exact ((convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hd w) (fun w _ => hf w) (mem_univ x) (mem_univ z)).trans
        (mul_le_mul_of_nonneg_left hz hB)
  have he : ‖x + h • v - x‖ = h := by
    rw [add_sub_cancel_left,norm_smul,hv,Real.norm_of_nonneg hh.le,mul_one]
  have hy : x + h • v ∈ closedBall x h := by rw [mem_closedBall,dist_eq_norm,he]
  have hr := (convex_closedBall x h).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hg.differentiable (by norm_num) z) hball (mem_closedBall_self hh.le) hy
  rw [he,add_sub_cancel_left,map_smul] at hr
  rw [dist_comm,dist_eq_norm]
  apply le_of_mul_le_mul_right _ hh
  rw [mul_comm _ h,← show ∀ w : F, ‖h • w‖ = h * ‖w‖ from fun w => by
    rw [norm_smul,Real.norm_of_nonneg hh.le],smul_sub,smul_inv_smul₀ hh.ne']
  exact hr

theorem direction_continuous (hc : Continuous f.uncurry)
    (hf : ∀ p, ContDiff ℝ 2 (f p)) (hB : 0 ≤ B)
    (hb : ∀ p x, ‖iteratedFDeriv ℝ 2 (f p) x‖ ≤ B)
    {v : Point} (hv : ‖v‖ = 1) :
    Continuous (fun z : P × Point => fderiv ℝ (f z.1) z.2 v) := by
  let q (h : ℝ) (z : P × Point) := h⁻¹ • (f z.1 (z.2 + h • v) - f z.1 z.2)
  have hq (h : ℝ) : Continuous (q h) :=
    continuous_const.smul ((hc.comp (continuous_fst.prodMk
      (continuous_snd.add continuous_const))).sub hc)
  have ht : TendstoUniformly q (fun z => fderiv ℝ (f z.1) z.2 v) (𝓝[>] (0:ℝ)) := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    have hl := (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).const_mul B
    rw [mul_zero] at hl
    filter_upwards [self_mem_nhdsWithin,hl.eventually (gt_mem_nhds hε)] with h hh hh'
    intro z
    exact (unit_quotient (hf z.1) hB (hb z.1) hv hh z.2).trans_lt hh'
  exact ht.continuous (Eventually.of_forall hq).frequently

theorem fderiv_continuous (hc : Continuous f.uncurry)
    (hf : ∀ p, ContDiff ℝ 2 (f p)) (hB : 0 ≤ B)
    (hb : ∀ p x, ‖iteratedFDeriv ℝ 2 (f p) x‖ ≤ B) :
    Continuous (Function.uncurry fun p => fderiv ℝ (f p)) := by
  have h₁ := direction_continuous hc hf hB hb (v := (1,0)) (by simp [Prod.norm_def])
  have h₂ := direction_continuous hc hf hB hb (v := (0,1)) (by simp [Prod.norm_def])
  let L := smulRightL ℝ ℝ ℝ Point F (fst ℝ ℝ ℝ)
  let R := smulRightL ℝ ℝ ℝ Point F (snd ℝ ℝ ℝ)
  refine ((L.continuous.comp h₁).add (R.continuous.comp h₂)).congr ?_
  intro z
  apply ContinuousLinearMap.ext
  intro x
  change x.1 • fderiv ℝ (f z.1) z.2 (1,0) + x.2 • fderiv ℝ (f z.1) z.2 (0,1) =
    fderiv ℝ (f z.1) z.2 x
  rw [← map_smul,← map_smul,← map_add]
  simp

theorem uniform_jets (hc : Continuous f.uncurry)
    (hf : ∀ p, ContDiff ℝ (m+1:ℕ) (f p)) (hB : 0 ≤ B)
    (hb : ∀ p, ∀ k ≤ m+1, ∀ x, ‖iteratedFDeriv ℝ k (f p) x‖ ≤ B) :
    CJets m f := by
  induction m generalizing F with
  | zero => exact CJets.of_continuous hc
  | succ n ih =>
    refine CJets.succ (fun p => (hf p).of_le (by simp)) hc (ih ?_ ?_ ?_)
    · exact fderiv_continuous hc (fun p => (hf p).of_le (by exact_mod_cast
        (show 2 ≤ n+1+1 by omega))) hB
        (fun p => hb p 2 (by omega))
    · exact fun p => (hf p).fderiv_right (by simp)
    · intro p k hk x
      rw [norm_iteratedFDeriv_fderiv]
      exact hb p _ (Nat.succ_le_succ hk) x

theorem scalar_jets {e : ℝ} {φ lam : ℝ → ℝ} {Z : Event → ℝ} {I : Set ℝ}
    (h : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10)
    (A : Admissible e I (signedDensity φ) Z) (hi : UniqueDiffOn ℝ I)
    (hl : ContDiffOn ℝ 1 lam I)
    (hB : 0 ≤ B) (hf : ∀ t ∈ I,
      Bounded (domain e) (m+1) B (rescale Z t (lam t))) :
    CJets m (fun t : I => scalarPath (signedDensity φ) lam Z t) := by
  obtain ⟨C,hC,hg⟩ := spatial_estimate h he he' m hB
  have hu (t : I) := hg I Z lam t A t.property (hf t t.property)
  apply uniform_jets _ (fun t => (hu t).1) hC (fun t => (hu t).2)
  exact (A.path_C1 hi hl).continuousOn.comp_continuous
    (continuous_fst.subtypeVal.prodMk continuous_snd) (fun z => ⟨z.1.property,trivial⟩)

end GsqgSingular.LateProfile
