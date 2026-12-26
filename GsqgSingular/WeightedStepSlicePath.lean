/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepSliceLift

@[expose] public section

/-!
# Joint space-time continuity and a uniform estimate for coefficients

One interval carries all paths. The supremum in time stays inside
the absolute frequency sum. In particular no factor proportional to
the mesh size is required.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Horizontal.VerticalJet
open Horizontal (value value_tendsto)
open Horizontal.Capped (Grid phase)
open scoped ContDiff Topology

variable {α ε K u x y : ℝ} {M a b : ℕ} {G : Grid}
    {φ : ℝ → ℝ} (w : StripProfile α ε φ)
    {X X' : ℤ → Course ε M u}

def atClock (X : ℤ → Course ε M u) (t : Icc u 0) (j : ℤ) := X j t

def pathRegion (ε u : ℝ) : Set (Icc u (0:ℝ) × ℝ × ℝ) :=
  univ ×ˢ univ ×ˢ domain ε

theorem value_joint (X : Course ε M u) (b : ℕ) :
    ContinuousOn (fun z : Icc u (0:ℝ) × ℝ × ℝ => value b (X z.1) z.2.2) (pathRegion ε u) := by
  intro z hz
  refine value_tendsto b ((X.continuous.comp continuous_fst).continuousWithinAt.tendsto)
    ?_ hz.2.2
  exact (continuous_snd.comp continuous_snd).continuousWithinAt.tendsto_nhdsWithin
    (fun _ h => h.2.2)

theorem mixed_joint (h : ∀ t, CutAt G K (atClock X t)) (a b : ℕ) :
    ContinuousOn (fun z : Icc u (0:ℝ) × ℝ × ℝ =>
      mixedSlice G (atClock X z.1) a b z.2.1 z.2.2) (pathRegion ε u) := by
  simp only [fun t => (h t).mixed_sum]
  refine continuousOn_finsetSum _ fun j _ => ContinuousOn.mul ?_ (value_joint (X j) b)
  exact (show Continuous (fun z : Icc u (0:ℝ) × ℝ × ℝ =>
      (Complex.I * (G.freq j:ℂ))^a * phase G j z.2.1) by unfold phase; fun_prop).continuousOn

include w

theorem partial_joint (h : ∀ t, CutAt G K (atClock X t)) (a : ℕ) (hb : b ≤ M) :
    ContinuousOn (fun z : Icc u (0:ℝ) × ℝ × ℝ =>
      partialSlice G (atClock X z.1) a b z.2.1 z.2.2) (pathRegion ε u) := by
  refine (Complex.continuous_re.comp_continuousOn (mixed_joint h a b)).congr ?_
  exact fun z hz => (h z.1).real_iterated w.width w.thin a hb _ hz.2.2

theorem partial_joint_distance
    (h : ∀ t, CutAt G K (atClock X t)) (h' : ∀ t, CutAt G K (atClock X' t))
    (a : ℕ) (hb : b ≤ M)
    (hs : Summable (fun j => (1+|G.freq j|)^a * ‖X' j - X j‖)) (t : Icc u 0)
    (x : ℝ) (hy : y ∈ domain ε) :
    dist (partialSlice G (atClock X t) a b x y) (partialSlice G (atClock X' t) a b x y) ≤
      ∑' j, (1+|G.freq j|)^a * ‖X' j - X j‖ := by
  refine le_trans ((h t).partial_distance w (h' t)
    (B := atClock X t) (B' := atClock X' t) (fun _ => rfl) (fun _ => rfl) a hb x hy) ?_
  refine (((h' t).sub (h t)).moment a).tsum_le_tsum (fun j => ?_) hs
  exact mul_le_mul_of_nonneg_left ((X' j - X j).norm_coe_le_norm t) (by positivity)

theorem partial_joint_limit {I : Type*} {l : Filter I} {F : I → ℤ → Course ε M u}
    (h : ∀ t, CutAt G K (atClock X t)) (h' : ∀ i t, CutAt G K (atClock (F i) t))
    (hb : b ≤ M)
    (hs : ∀ i, Summable (fun j => (1+|G.freq j|)^a * ‖F i j - X j‖))
    (ht : Tendsto (fun i => ∑' j, (1+|G.freq j|)^a * ‖F i j - X j‖) l (𝓝 0)) :
    TendstoUniformlyOn (fun i (z : Icc u (0:ℝ) × ℝ × ℝ) =>
      partialSlice G (atClock (F i) z.1) a b z.2.1 z.2.2)
      (fun z => partialSlice G (atClock X z.1) a b z.2.1 z.2.2) l (pathRegion ε u) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with i hi
  exact fun z hz => (partial_joint_distance w h (h' i) a hb (hs i) z.1 z.2.1 hz.2.2).trans_lt hi

end GsqgSingular.WeightedStep

