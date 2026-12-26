module

public import GsqgSingular.PropagatorContinuity
public import Mathlib.Topology.UniformSpace.CompactConvergence

@[expose] public section

/-! # Moving left endpoints in ev:cont

Use the coefficients extended continuously to the common horizon.
A solution on the active interval is the restriction of the solution
on that horizon with data at the same time. Evaluating it at max(r,t)
then gives the required constant extension to the left of r.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set Filter MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b r s : ℝ} {ι : Type*} {l : Filter ι}

section Extension

omit [NormedSpace ℝ E]

/-- Extend by the trace at r. -/
def extendLeft (r : ℝ) (X : ℝ → E) (t : ℝ) := X (max r t)

theorem extendLeft_continuousOn {X : ℝ → E} (hX : ContinuousOn X (Icc r b)) :
    ContinuousOn (extendLeft r X) (Icc a b) := by
  by_cases hr : r ≤ b
  · exact hX.comp ((continuous_const (y := r)).max continuous_id).continuousOn
      (fun _ ht => ⟨le_max_left _ _, max_le hr ht.2⟩)
  · exact (continuousOn_const (c := X r)).congr
      (fun t ht => by rw [extendLeft, max_eq_left (ht.2.trans (le_of_not_ge hr))])

/-- Uniform convergence is preserved when the constant extensions start
at different, converging times. -/
theorem extendLeft_tendstoUniformlyOn {X : ℝ → E} {X' : ι → ℝ → E} {r' : ι → ℝ}
    (hX : ContinuousOn X (Icc a b)) (hr : r ∈ Icc a b) (hr' : ∀ i, r' i ∈ Icc a b)
    (hlimit : TendstoUniformlyOn X' X l (Icc a b)) (hu : Tendsto r' l (𝓝 r)) :
    TendstoUniformlyOn (fun i => extendLeft (r' i) (X' i)) (extendLeft r X) l (Icc a b) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hX) _ (half_pos hε)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlimit _ (half_pos hε),
    Metric.tendsto_nhds.mp hu δ hδ] with i hi hu'
  intro t ht
  have ht₁ : max r t ∈ Icc a b := ⟨hr.1.trans (le_max_left _ _),max_le hr.2 ht.2⟩
  have ht₂ : max (r' i) t ∈ Icc a b :=
    ⟨(hr' i).1.trans (le_max_left _ _),max_le (hr' i).2 ht.2⟩
  have hw : dist (max r t) (max (r' i) t) < δ := by
    refine (lipschitzWith_max.dist_le_mul (r,t) (r' i,t)).trans_lt ?_
    simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,NNReal.coe_one,one_mul,
      dist_comm r] using hu'
  exact lt_of_le_of_lt (dist_triangle _ (X (max (r' i) t)) _)
    ((add_lt_add (hd _ ht₁ _ ht₂ hw) (hi _ ht₂)).trans_eq (add_halves ε))

end Extension

variable [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {F : ℝ → E}
    (hA : ContinuousOn A (Icc a b)) (hF : IntervalIntegrable F volume a b)

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem restrict_integrable (hr : r ∈ Icc a b) :
    IntervalIntegrable F volume a b → IntervalIntegrable F volume r b :=
  fun h => h.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hr) right_mem_uIcc)

/-- The equation is solved on [r,b] before extending the resulting path. -/
def moving (hr : r ∈ Icc a b) (s : ℝ) (x : E) : ℝ → E :=
  extendLeft r (solveInt (hA.mono (Icc_subset_Icc_left hr.1))
    (restrict_integrable hr hF) s x)

theorem moving_eqOn (hr : r ∈ Icc a b) (hs : s ∈ Icc r b) (x : E) :
    EqOn (moving hA hF hr s x) (extendLeft r (solveInt hA hF s x)) (Icc a b) := by
  have hsub : Icc r b ⊆ Icc a b := Icc_subset_Icc_left hr.1
  have hX := solveInt_solves hA hF (hsub hs) x
  have hY : Solves A F r b s x (solveInt hA hF s x) := by
    refine ⟨hX.1.mono (uIcc_subset_uIcc (Icc_subset_uIcc hr) right_mem_uIcc),hX.2.1,?_⟩
    filter_upwards [hX.2.2] with t ht
    exact fun hw => ht (hsub hw)
  have hi := restrict_integrable hr hF
  have he := solves_unique (hA.mono hsub) hi hs (solveInt_solves (hA.mono hsub) hi hs x) hY
  exact fun t ht => he (show max r t ∈ Icc r b from ⟨le_max_left _ _,max_le hr.2 ht.2⟩)

theorem moving_continuousOn (hr : r ∈ Icc a b) (hs : s ∈ Icc r b) (x : E) :
    ContinuousOn (moving hA hF hr s x) (Icc a b) :=
  extendLeft_continuousOn (solveInt_continuousOn _ (restrict_integrable hr hF) hs x)

theorem moving_solves (hr : r ∈ Icc a b) (hs : s ∈ Icc r b) (x : E) :
    Solves A F r b s x (moving hA hF hr s x) := by
  have hi := restrict_integrable hr hF
  have hc := hA.mono (Icc_subset_Icc_left hr.1)
  have hm := solveInt_mild hc hi hs x
  apply (solves_iff_mild hc hi hs).mpr
  refine ⟨(moving_continuousOn hA hF hr hs x).mono (Icc_subset_Icc_left hr.1), ?_⟩
  intro t ht
  unfold moving extendLeft
  rw [max_eq_right ht.1,hm.2 t ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro w hw
  simp only [max_eq_right (uIcc_subset_Icc hs ht hw).1]

/-- Fixed-frequency convergence on the *common* horizon with constant
left extensions. Both the left endpoint and the time carrying the data
can move independently. The latter may be the terminal time. -/
theorem moving_tendstoUniformlyOn
    {A' : ι → ℝ → E →L[ℝ] E} {F' : ι → ℝ → E} {s' r' : ι → ℝ} {x' : ι → E} {x : E}
    (hA' : ∀ i, ContinuousOn (A' i) (Icc a b))
    (hF' : ∀ i, IntervalIntegrable (F' i) volume a b)
    (hr : r ∈ Icc a b) (hr' : ∀ i, r' i ∈ Icc a b)
    (hs : s ∈ Icc r b) (hs' : ∀ i, s' i ∈ Icc (r' i) b)
    (ha : Tendsto (fun i => ∫ v in a..b, ‖A v - A' i v‖) l (𝓝 0))
    (hf : Tendsto (fun i => ∫ v in a..b, ‖F v - F' i v‖) l (𝓝 0))
    (hv : Tendsto r' l (𝓝 r)) (hu : Tendsto s' l (𝓝 s)) (hx : Tendsto x' l (𝓝 x)) :
    TendstoUniformlyOn (fun i => moving (hA' i) (hF' i) (hr' i) (s' i) (x' i))
      (moving hA hF hr s x) l (Icc a b) := by
  have hs₀ := Icc_subset_Icc_left hr.1 hs
  have hs₁ (i : ι) := Icc_subset_Icc_left (hr' i).1 (hs' i)
  have hl := solveInt_tendstoUniformlyOn hA hA' hF hF' hs₀ hs₁ ha hf hu hx
  have hm := extendLeft_tendstoUniformlyOn (solveInt_continuousOn hA hF hs₀ x) hr hr' hl hv
  exact (hm.congr_right (moving_eqOn hA hF hr hs x).symm).congr
    (.of_forall fun i => (moving_eqOn (hA' i) (hF' i) (hr' i) (hs' i) (x' i)).symm)

end GsqgSingular.Propagator
