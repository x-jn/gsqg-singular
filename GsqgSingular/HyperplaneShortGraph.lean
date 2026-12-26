module

public import GsqgSingular.HyperplaneFrozenGraph

@[expose] public section

/-!
# The three short-window estimates for a full complex graph coefficient

The estimates include the switch at equality of the two rates.
The moving perturbation estimate is uniform down to every positive
frequency. The star norm and the response norm use the same
single-strip normalization.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set Filter GsqgSingular.Propagator
open Band (Scales Profile)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε : ℝ}

theorem short_graph_inverse (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C > 0, ∀ {μ l L k a t r₀ : ℝ} {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν},
      Tuned ν q R μ l → 1 ≤ L → k ∈ Ioc (0:ℝ) (7/2) →
      Choice ν q (l*k) (l*μ) P Y → t - a ≤ 2 * L / (l * μ) → 0 < r₀ →
      ∀ hL : ContinuousOn (fun _ => graphOperator s p (l*k) 0) (Icc a t),
        GraphFrozenEstimate s p hL (graphProjection s p P) (l*k)
          (radius (l*μ) r₀) (C * cost L μ k) := by
  obtain ⟨C,hC,h⟩ := short_inverse s p
  refine ⟨2*C,by positivity,?_⟩
  intro μ l L k a t r₀ P Y v hL hk hc htime h₀ hG
  have hA : ContinuousOn (fun _ => atFrequency s p (l*k) 0) (Icc a t) := continuousOn_const
  rw [mul_assoc (2:ℝ)]
  exact (h v hL hk hc htime h₀ hA).graph s p (mul_pos (v.pos s p) hk.1) hG

theorem short_graph_forward (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C > 0, ∀ {μ l k a t : ℝ},
      Tuned ν q R μ l → k ∈ Ioc (0:ℝ) (7/2) → Band.sigma ν q (l*k) 0 < l*μ →
      ∀ hL : ContinuousOn (fun _ => graphOperator s p (l*k) 0) (Icc a t),
        ∀ r ∈ Icc a t, ∀ u ∈ Icc r t,
          ‖flow hL r u‖ ≤ C * (1 + (u - r)) * Real.exp (l*μ * (u - r)) := by
  obtain ⟨C,hC,h⟩ := short_forward s p
  refine ⟨C,hC,?_⟩
  intro μ l k a t v hk hσ hG r hr u hu
  have hA : ContinuousOn (fun _ => atFrequency s p (l*k) 0) (Icc a t) := continuousOn_const
  have he : flow hG r u = graphProjection s p (flow hA r u) :=
    constant_graph_flow s p hA hG hr (Icc_subset_Icc_left hr.1 hu)
  rw [he,graphProjection_norm]
  exact h v hk hσ hA r hr u hu

theorem short_graph_perturbation (s : Scales q R ε) (p : Profile ε ν)
    {l₀ : ℝ} (hl₀ : 0 < l₀) (M : ℝ) :
    ∃ C > 0, ∀ {a t δ k l η : ℝ} (w : Schedule a t δ)
      (_hk : k ∈ Ioc (0:ℝ) (7/2)), l₀ ≤ l → ∀ r ∈ Icc a t, w.lam r ≤ M →
      |w.lam r - l| + w.shear r ≤ η → ∀ f : FullGraph ν,
      graphStar s p (l*k) ((w.graphField s p k r - graphOperator s p (l*k) 0) f) ≤
        C * η * ‖(graphEquiv s p).symm f‖ := by
  obtain ⟨C,hC,h⟩ := short_perturbation s p hl₀ M
  refine ⟨2*C,by positivity,?_⟩
  intro a t δ k l η w hk hl r hr hm hη f
  let A := (w.evolution s p hk.1.le).A r
  let B := atFrequency s p (l*k) 0
  let X := (graphEquiv s p).symm f
  have hκ := mul_pos (hl₀.trans_le hl) hk.1
  have hη₀ := (add_nonneg (abs_nonneg _) (w.shear_nonneg _ hr)).trans hη
  have hc : 0 ≤ C * η := by positivity
  have he : (graphEquiv s p).symm ((w.graphField s p k r - graphOperator s p (l*k) 0) f) =
      block (A-B) (A-B) X := by
    change (graphEquiv s p).symm (graphProjection s p A f - graphProjection s p B f) = _
    rw [map_sub,graphProjection_pull,graphProjection_pull]
    rfl
  rw [graphStar,he]
  refine (doubleStar_parts hκ _).2.2.trans ?_
  have h₁ := (h w hk hl r hr hm hη X.fst).trans
    (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ X) hc)
  have h₂ := (h w hk hl r hr hm hη X.snd).trans
    (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ X) hc)
  exact (add_le_add h₁ h₂).trans_eq (by unfold X; ring)

variable {k h a t : ℝ} {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}

theorem Choice.graph_projection (v : Choice ν q k h P Y)
    (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k) :
    let Q := graphProjection s p P
    let A := graphOperator s p k 0
    (∀ f, Q (Q f) = Q f) ∧ (∀ f, Q (A f) = A (Q f)) := by
  intro Q T
  dsimp only [Q,T]
  obtain ⟨hi,hc⟩ := v.projection s p hk
  constructor
  · intro f
    obtain ⟨X,rfl⟩ := (graphEquiv s p).surjective f
    rw [graphProjection_apply,graphProjection_apply]
    change graphEquiv s p (WithLp.toLp 2 (P (P X.fst),P (P X.snd))) =
      graphEquiv s p (WithLp.toLp 2 (P X.fst,P X.snd))
    rw [hi,hi]
  intro f
  obtain ⟨X,rfl⟩ := (graphEquiv s p).surjective f
  rw [graphOperator_apply,graphProjection_apply,graphProjection_apply,graphOperator_apply]
  let A := atFrequency s p k 0
  change graphEquiv s p (WithLp.toLp 2 (P (A X.fst),P (A X.snd))) =
    graphEquiv s p (WithLp.toLp 2 (A (P X.fst),A (P X.snd)))
  unfold A
  rw [hc,hc]

/-- The integral formula of ev:frozen is a genuine two-point right
inverse, uniquely characterized by the complementary endpoint data. -/
theorem Choice.graph_frozen (v : Choice ν q k h P Y)
    (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k) (hat : a ≤ t)
    (hA : ContinuousOn (fun _ => graphOperator s p k 0) (Icc a t))
    {F : ℝ → FullGraph ν} (hF : IntervalIntegrable F volume a t) :
    let Q := graphProjection s p P
    let X := frozen hA Q hF
    Propagator.Solves (fun _ => graphOperator s p k 0) F a t a (X a) X ∧
      Q (X a) = X a ∧ Q (X t) = 0 ∧
      ∀ U : ℝ → FullGraph ν, Propagator.Solves (fun _ => graphOperator s p k 0)
        F a t a (U a) U → Q (U a) = U a → Q (U t) = 0 → EqOn U X (Icc a t) := by
  intro Q X
  obtain ⟨hi,hc⟩ := v.graph_projection s p hk
  exact ⟨frozen_solves hA Q hF hat,frozen_initial hA Q hF hat hi (fun _ _ => hc),
    frozen_terminal hA Q hF hat hi (fun _ _ => hc),
    fun _ => frozen_unique hA Q hF hat hi (fun _ _ => hc)⟩

end GsqgSingular.Hyperplane
