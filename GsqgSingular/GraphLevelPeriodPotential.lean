/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelPeriodic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

/-!
# Restriction of the convolution on a period cell

Use horizontal displacement and vertical source coordinates. For a source
that vanishes near the seam, integrating over the period cell is equal to
the strip formula with the horizontal kernel restricted to one period.
-/

noncomputable section

namespace GsqgSingular.GraphLevel

open Set Filter MeasureTheory
open scoped ContDiff

variable {L e : ℝ} {K : ℝ → ℝ → ℝ} {p lam : ℝ → ℝ}
  {I : Set ℝ} {Z : Event → ℝ}

def periodInterval (L : ℝ) := Icc (-(L/2)) (L/2)
def periodCell (L : ℝ) : Set Point := periodInterval L ×ˢ periodInterval L

theorem measurable_periodCell (L : ℝ) : MeasurableSet (periodCell L) :=
  measurableSet_Icc.prod measurableSet_Icc

/-- Only the horizontal displacement is cut at the period endpoints. -/
def onPeriod (L : ℝ) (K : ℝ → ℝ → ℝ) (r v : ℝ) : ℝ :=
  (periodInterval L).indicator (fun u => K u v) r

theorem StripKernel.onPeriod (hK : StripKernel K) (L : ℝ) :
    StripKernel (onPeriod L K) := by
  let S := {q : Point | q.1 ∈ periodInterval L}
  have hm : MeasurableSet S := measurable_fst measurableSet_Icc
  have he : Function.uncurry (GraphLevel.onPeriod L K) = S.indicator (Function.uncurry K) := by
    ext q
    simp [GraphLevel.onPeriod,S,indicator,Function.uncurry]
  exact ⟨he.symm ▸ hK.measurable.indicator hm,
    fun A => he.symm ▸ (hK.integral A).indicator hm⟩

/-- A genuinely periodic kernel need only be locally integrable on the
plane. Cutting the horizontal variable gives the strip assumption. -/
theorem onPeriod_of_locallyIntegrable (L : ℝ) (hm : Measurable (Function.uncurry K))
    (hi : LocallyIntegrable (Function.uncurry K) volume) :
    StripKernel (onPeriod L K) := by
  let S := (periodInterval L) ×ˢ (univ : Set ℝ)
  have hs : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have he : Function.uncurry (onPeriod L K) = S.indicator (Function.uncurry K) := by
    ext q
    change (periodInterval L).indicator (fun u => K u q.2) q.1 = _
    by_cases hx : q.1 ∈ periodInterval L
    · rw [indicator_of_mem hx,indicator_of_mem (show q ∈ S from ⟨hx,trivial⟩)]
      rfl
    · rw [indicator_of_notMem hx,indicator_of_notMem (show q ∉ S from fun h => hx h.1)]
  refine ⟨he.symm ▸ hm.indicator hs, fun A => ?_⟩
  rw [he,integrable_indicator_iff hs, IntegrableOn]
  unfold S GraphKernel.slab
  rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_restrict,
    ← Measure.volume_eq_prod]
  exact hi.integrableOn_isCompact (isCompact_Icc.prod isCompact_Icc)

/-- Use vertical source coordinates in the period cell. -/
def cellIntegrand (K : ℝ → ℝ → ℝ) (w : Field) (z q : Point) : ℝ :=
  K q.1 (z.2-q.2) * w (z.1-q.1,q.2)

def cellPotential (L : ℝ) (K : ℝ → ℝ → ℝ) (w : Field) (z : Point) : ℝ :=
  ∫ q in periodCell L, cellIntegrand K w z q

def verticalReflection (Y : ℝ) : Point ≃ᵐ Point where
  toFun q := (q.1,Y-q.2)
  invFun q := (q.1,Y-q.2)
  left_inv q := by simp
  right_inv q := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_const.sub measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_const.sub measurable_snd)

theorem verticalReflection_preserves (Y : ℝ) :
    MeasurePreserving (verticalReflection Y) volume volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod
    ((volume : Measure ℝ).measurePreserving_sub_left Y)

theorem cellPotential_eq (hL : 0 < L) (hwide : 5/2 < L) {w : Field}
    (hw : ∀ z : Point, 5/4 ≤ |z.2| → w z = 0) (z : Point)
    (hint : Integrable (fun q : Point => onPeriod L K q.1 q.2 * w (z-q))) :
    IntegrableOn (cellIntegrand K (periodize hL w) z) (periodCell L) ∧
    cellPotential L K (periodize hL w) z = potential (onPeriod L K) w z := by
  let f := cellIntegrand K (periodize hL w) z
  let g (q : Point) := onPeriod L K q.1 q.2 * w (z-q)
  have he : (periodCell L).indicator f = g ∘ verticalReflection z.2 := by
    ext q
    change (periodCell L).indicator f q =
      onPeriod L K q.1 (z.2-q.2) * w (z - (q.1,z.2-q.2))
    rw [show z - (q.1,z.2-q.2) = (z.1-q.1,q.2) by ext <;> simp]
    by_cases hr : q.1 ∈ periodInterval L
    · rw [onPeriod,indicator_of_mem hr]
      by_cases hu : q.2 ∈ periodInterval L
      · rw [indicator_of_mem (show q ∈ periodCell L from ⟨hr,hu⟩)]
        unfold f cellIntegrand
        exact congrArg (K q.1 (z.2-q.2) * ·) (periodize_chart hL hwide hw
          (z := (z.1-q.1,q.2)) ((abs_le.mpr hu).trans_lt (by linarith)))
      · have h : L/2 < |q.2| := lt_of_not_ge (mt abs_le.mp hu)
        rw [indicator_of_notMem (show q ∉ periodCell L from fun hh => hu hh.2),
          hw _ (by change 5/4 ≤ |q.2|; linarith),mul_zero]
    · rw [onPeriod,indicator_of_notMem hr,zero_mul,
        indicator_of_notMem (show q ∉ periodCell L from fun hh => hr hh.1)]
  constructor
  · rw [← integrable_indicator_iff (measurable_periodCell L), he]
    exact (verticalReflection_preserves z.2).integrable_comp_of_integrable hint
  · unfold cellPotential
    rw [← integral_indicator (measurable_periodCell L), he]
    exact (verticalReflection_preserves z.2).integral_comp' g

theorem Admissible.cell_restriction (A : Admissible e I p Z)
    (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I) (hn : Normalized e p)
    (hK : StripKernel (onPeriod L K)) (hL : 0 < L) (hwide : 5/2 < L)
    {t : ℝ} (ht : t ∈ I) (X : ℝ) {y : ℝ} (hy : y ∈ bands e) :
    let w := periodize hL (scalarPath p lam Z t)
    let z := (X,y + Z ((t,lam t * X),y))
    IntegrableOn (cellIntegrand K w z) (periodCell L) ∧
    cellPotential L K w z =
      graphPotential (onPeriod L K) (lam t) p (slice Z t) (lam t * X,y) := by
  intro w z
  have hs (q : Point) : 5/4 ≤ |q.2| → scalarPath p lam Z t q = 0 :=
    (A.W_bounds ht q.1 q.2 hn.upper hn.mass).2.2
  have h := cellPotential_eq hL hwide hs z
    (A.potential_integrable hi hl hn hK ht z)
  exact ⟨h.1,h.2.trans (A.potential_on_graph hi hl hn hK ht hy X)⟩

/-- A vertical period of the Green function is inherited by the stream. -/
theorem cellPotential_vertical (L : ℝ) (w : Field)
    (hK : ∀ r, Function.Periodic (K r) L) (X : ℝ) :
    Function.Periodic (fun Y => cellPotential L K w (X,Y)) L := by
  intro Y
  unfold cellPotential
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  change K q.1 (Y+L-q.2) * w (X-q.1,q.2) = K q.1 (Y-q.2) * w (X-q.1,q.2)
  rw [add_sub_right_comm,hK q.1 (Y-q.2)]

/-- For a periodic stream, its differential agrees with the differential
in the translated central chart. -/
theorem vertical_differential (hL : 0 < L) {F : Field}
    (hF : ∀ X, Function.Periodic (fun Y => F (X,Y)) L) (z : Point) :
    fderiv ℝ F z = fderiv ℝ F (wrap hL z) := by
  obtain ⟨n,hn⟩ := center_translates hL z.2
  have he : F = fun x : Point => F (x - (0,n • L)) := by
    ext x
    simp only [Prod.sub_def,sub_zero]
    exact ((hF x.1).zsmul n |>.sub_eq x.2).symm
  calc
    _ = fderiv ℝ (fun x : Point => F (x - (0,n • L))) z := congrArg (fun f => fderiv ℝ f z) he
    _ = fderiv ℝ F (wrap hL z) := by
      rw [fderiv_comp_sub]
      simp only [wrap,Prod.sub_def,sub_zero,hn]

end GsqgSingular.GraphLevel
