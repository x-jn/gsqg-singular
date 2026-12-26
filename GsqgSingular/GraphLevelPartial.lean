/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A joint derivative up to the boundary of a product

Only the first factor must be convex. In particular the other factor
may consist of disjoint closed intervals.
-/

noncomputable section
open Set Metric Filter
open scoped Topology

namespace GsqgSingular.GraphLevel

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {s : Set E} {t : Set F} {f : E × F → G}
  {U : E × F → E →L[ℝ] G} {V : E × F → F →L[ℝ] G}

/-- On each horizontal segment the mean value inequality compares with
the differential at p, uniformly as the second variable approaches p. -/
theorem hasFDerivWithinAt_prod (p : E × F) (hp : p ∈ s ×ˢ t) (hs : Convex ℝ s)
    (hf : ∀ y ∈ t, ∀ x ∈ s, HasFDerivWithinAt (fun a => f (a,y)) (U (x,y)) s x)
    (hg : ∀ x ∈ s, ∀ y ∈ t, HasFDerivWithinAt (fun b => f (x,b)) (V (x,y)) t y)
    (hu : ContinuousOn U (s ×ˢ t)) (_hv : ContinuousOn V (s ×ˢ t)) :
    HasFDerivWithinAt f ((U p).coprod (V p)) (s ×ˢ t) p := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have he := half_pos hε
  obtain ⟨r,hr,hU⟩ := Metric.continuousWithinAt_iff.mp (hu p hp) _ he
  have hV := (hg p.1 hp.1 p.2 hp.2).isLittleO.bound he
  have hy : Tendsto Prod.snd (𝓝[s ×ˢ t] p) (𝓝[t] p.2) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin mapsTo_snd_prod
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hr),
    hy.eventually hV] with q hq hqr hY
  have hu' : dist q.1 p.1 < r ∧ dist q.2 p.2 < r := by
    rwa [mem_ball,Prod.dist_eq,max_lt_iff] at hqr
  have hD (a : E) (ha : a ∈ s ∩ ball p.1 r) :
      HasFDerivWithinAt (fun x => f (x,q.2)) (U (a,q.2)) (s ∩ ball p.1 r) a :=
    (hf q.2 hq.2 a ha.1).mono inter_subset_left
  have hB (a : E) (ha : a ∈ s ∩ ball p.1 r) : ‖U (a,q.2) - U p‖ ≤ ε/2 := by
    rw [← dist_eq_norm]
    exact (hU (x := (a,q.2)) ⟨ha.1,hq.2⟩
      (Prod.dist_eq.trans_lt (max_lt ha.2 hu'.2))).le
  have hX := (hs.inter (convex_ball p.1 r)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    hD hB ⟨hp.1,mem_ball_self hr⟩ ⟨hq.1,hu'.1⟩
  have hsplit : f q - f p - (U p).coprod (V p) (q-p) =
      (f (q.1,q.2) - f (p.1,q.2) - U p (q.1-p.1)) +
      (f (p.1,q.2) - f (p.1,p.2) - V p (q.2-p.2)) := by
    change f (q.1,q.2) - f (p.1,p.2) - (U p (q.1-p.1) + V p (q.2-p.2)) = _
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add hX hY).trans ?_)
  exact (add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le (q-p)) he.le)
      (mul_le_mul_of_nonneg_left (norm_snd_le (q-p)) he.le)).trans_eq (by ring)


/-- With uniqueness on the product, continuous partials give joint C¹. -/
theorem contDiffOn_one_prod (hs : Convex ℝ s) (hd : UniqueDiffOn ℝ (s ×ˢ t))
    (hf : ∀ y ∈ t, ∀ x ∈ s, HasFDerivWithinAt (fun a => f (a,y)) (U (x,y)) s x)
    (hg : ∀ x ∈ s, ∀ y ∈ t, HasFDerivWithinAt (fun b => f (x,b)) (V (x,y)) t y)
    (hu : ContinuousOn U (s ×ˢ t)) (hv : ContinuousOn V (s ×ˢ t)) :
    ContDiffOn ℝ 1 f (s ×ˢ t) := by
  have h p hp := hasFDerivWithinAt_prod p hp hs hf hg hu hv
  have hc : ContinuousOn (fun p => (U p).coprod (V p)) (s ×ˢ t) :=
    (hu.clm_comp (continuousOn_const (c := ContinuousLinearMap.fst ℝ E F))).add
      (hv.clm_comp (continuousOn_const (c := ContinuousLinearMap.snd ℝ E F)))
  refine (contDiffOn_succ_iff_fderivWithin (n := 0) hd).mpr
    ⟨fun p hp => (h p hp).differentiableWithinAt,by simp,contDiffOn_zero.mpr ?_⟩
  exact hc.congr (fun p hp => (h p hp).fderivWithin (hd p hp))

end GsqgSingular.GraphLevel
