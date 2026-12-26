/- Jianuo Xu, 2026. CC BY 4.0.
   The uniform superposition estimate adapts Gsqg/FlowSmooth.lean of
   x-jn/gsqg-blowup at 5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.FlowJets
public import GsqgSingular.FlowSmooth

@[expose] public section

/-!
# Parameter dependence of rescaled path equations

Joint continuity of spatial derivatives passes to a uniformly contracting
fixed point. A superposition operator evaluates a time-dependent vector
field on a continuous curve. Its time argument is an external parameter,
so this operator needs no derivative in time.
-/

noncomputable section
open Set Metric Filter ContinuousLinearMap
open scoped ContDiff NNReal Topology
namespace GsqgSingular.TorusFlow
open FlowImplicit FlowSmooth

variable {P : Type*} [TopologicalSpace P]

section FixedPoint
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {H : P → X × Y → Y} {g : P → X → Y} {K : ℝ≥0}

private theorem linearization_at {L : X × Y →L[ℝ] Y}
    (hu : IsUnit (1 - L.comp (inr ℝ X Y))) :
    ContDiffAt ℝ ∞ (linearization (X := X) (Y := Y)) L := by
  have ha : ContDiffAt ℝ ∞ (fun A : X × Y →L[ℝ] Y =>
      1 - A.comp (inr ℝ X Y)) L :=
    contDiffAt_const.sub (contDiffAt_id.clm_comp contDiffAt_const)
  have hi : ContDiffAt ℝ ∞ Ring.inverse (1 - L.comp (inr ℝ X Y)) := by
    obtain ⟨v, hv⟩ := hu
    rw [← hv]
    exact contDiffAt_ringInverse ℝ v
  have hb : ContDiffAt ℝ ∞ (fun A : X × Y →L[ℝ] Y => A.comp (inl ℝ X Y)) L :=
    contDiffAt_id.clm_comp contDiffAt_const
  exact (hi.comp L ha).clm_comp hb

theorem family_fixed_point (hH : Family H) (hk : K < 1)
    (hL : ∀ p x, LipschitzWith K (fun y => H p (x,y)))
    (hg : ∀ p x, H p (x,g p x) = g p x) : Family g := by
  have hs (p : P) : ContDiff ℝ ∞ (g p) := by
    rw [← contDiffOn_univ]
    exact FlowImplicit.smooth uniqueDiffOn_univ (hH.slice p).contDiffOn hk
      (fun x _ => hL p x) (fun x _ => hg p x)
  have hc : Continuous g.uncurry := by
    rw [continuous_iff_continuousAt]
    intro z
    let y := g z.1 z.2
    have hm : Continuous (fun w : P × X => H w.1 (w.2, y)) :=
      hH.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    have ht := (hm.continuousAt (x := z)).tendsto
    rw [show H z.1 (z.2,y) = y from hg _ _] at ht
    have hz := (tendsto_const_nhds (x := y)).dist ht
    rw [dist_self] at hz
    have hbound := hz.div_const (1 - (K : ℝ))
    rw [zero_div] at hbound
    refine tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
        (Eventually.of_forall fun _ => dist_nonneg) ?_)
    apply Eventually.of_forall
    intro w
    change dist (g w.1 w.2) y ≤ _
    rw [dist_comm]
    have hk' : ContractingWith K (fun q => H w.1 (w.2,q)) := ⟨hk, hL _ _⟩
    exact hk'.dist_le_of_fixedPoint y (y := g w.1 w.2) (hg w.1 w.2)
  let A (p : P) (x : X) := fderiv ℝ (H p) (x, g p x)
  have hd (p : P) (x : X) : HasFDerivWithinAt (H p) (A p x)
      (univ ×ˢ univ) (x, g p x) :=
    ((hH.slice p).differentiable (by simp) _).hasFDerivAt.hasFDerivWithinAt
  have hu (p : P) (x : X) : IsUnit (1 - (A p x).comp (inr ℝ X Y)) :=
    unit_vertical (mem_univ x) (hd p x) hk (hL p x)
  have he : (fun p => fderiv ℝ (g p)) = fun p => linearization ∘ A p := by
    funext p x
    have h := derivative_of_linearization (mem_univ x) (hd p x) hk
      (fun z _ => hL p z) (g := g p) (fun z _ => hg p z) (linearization_eq (hu p x))
    exact (h.hasFDerivAt univ_mem).fderiv
  intro n
  induction n with
  | zero => exact Jets.zero hs hc
  | succ n ih =>
    refine Jets.succ hs hc ?_
    rw [he]
    have ha : Jets n A := (hH.deriv n).comp ((Jets.constant contDiff_id).prod ih)
    exact ha.post (fun p x => linearization_at (hu p x))

end FixedPoint

section Superposition
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : P × UnitSeg → Point → F}

/-- Substitution of the curve in the second, smooth argument. -/
def along (h : Family f) (p : P) (q : Arc Point) : Arc F :=
  ⟨fun t => f (p,t) (q t),
    h.continuous.comp ((continuous_const.prodMk continuous_id).prodMk q.continuous)⟩

theorem along_continuous (h : Family f) : Continuous (along h).uncurry := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact h.continuous.comp ((continuous_fst.fst.prodMk continuous_snd).prodMk
    (continuous_fst.snd.eval continuous_snd))

theorem along_deriv (h : Family f) (p : P) (q : Arc Point) :
    HasFDerivAt (along h p) (applyAlong (along h.deriv p q)) q := by
  let K := (univ : Set UnitSeg) ×ˢ closedBall (0 : Point) (‖q‖ + 1)
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
  let D (z : UnitSeg × Point) := fderiv ℝ (f (p,z.1)) z.2
  have hd : Continuous D :=
    h.deriv.continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have huc := hK.uniformContinuousOn_of_continuous hd.continuousOn
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  have hmin : 0 < min δ 1 := lt_min hδ one_pos
  filter_upwards [ball_mem_nhds q hmin] with v hv
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2 fun t => ?_
  change ‖f (p,t) (v t) - f (p,t) (q t) - fderiv ℝ (f (p,t)) (q t) (v t - q t)‖ ≤
    ε * ‖v-q‖
  let U := ball (q t) (min δ 1)
  have hq : q t ∈ U := mem_ball_self hmin
  have hv' : v t ∈ U := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist t) hv
  have hmem (y : Point) (hy : y ∈ U) : (t,y) ∈ K := by
    have hdist : dist y (q t) < 1 := lt_of_lt_of_le hy (min_le_right _ _)
    refine ⟨trivial, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le_norm_add_const_of_dist_le hdist.le).trans
      (add_le_add (q.norm_coe_le_norm t) le_rfl)
  have hdU (z : Point) (_ : z ∈ U) :
      HasFDerivWithinAt (f (p,t)) (D (t,z)) U z :=
    ((h.slice (p,t)).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
  have hb (z : Point) (hz : z ∈ U) : ‖D (t,z) - D (t,q t)‖ ≤ ε := by
    rw [← dist_eq_norm]
    refine (hclose _ (hmem _ hz) _ (hmem _ hq) ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact lt_of_lt_of_le hz (min_le_left _ _)
  exact ((convex_ball _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    hdU hb hq hv').trans (mul_le_mul_of_nonneg_left ((v-q).norm_coe_le_norm t) hε.le)

theorem along_smooth (h : Family f) (p : P) : ContDiff ℝ ∞ (along h p) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr ((along_continuous h).comp (continuous_const.prodMk continuous_id))
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun q => (along_deriv h p q).differentiableAt, by simp, ?_⟩
    have he : fderiv ℝ (along h p) = applyAlong ∘ along h.deriv p :=
      funext fun q => (along_deriv h p q).fderiv
    rw [he]
    have hA : ContDiff ℝ n (applyAlong (E := Point) (F := F)) :=
      @ContinuousLinearMap.contDiff ℝ (Arc (Point →L[ℝ] F)) (Arc Point →L[ℝ] Arc F) _ _ _ _ _ n _
    exact hA.comp (ih h.deriv)

theorem family_along (h : Family f) : Family (along h) := by
  intro n
  induction n generalizing F with
  | zero => exact Jets.zero (along_smooth h) (along_continuous h)
  | succ n ih =>
    refine Jets.succ (along_smooth h) (along_continuous h) ?_
    have he : (fun p => fderiv ℝ (along h p)) = fun p => applyAlong ∘ along h.deriv p :=
      funext fun p => funext fun q => (along_deriv h p q).fderiv
    rw [he]
    exact (ih h.deriv).clm _

end Superposition
end GsqgSingular.TorusFlow
