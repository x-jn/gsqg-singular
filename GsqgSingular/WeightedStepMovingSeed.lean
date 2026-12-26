/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepDifference
public import GsqgSingular.WeightedStepMovingJet
public import GsqgSingular.PropagatorWindowTrace
public import GsqgSingular.HyperplaneFullHigh

@[expose] public section

/-!
# Identification and regularity of the moving initial value

The condition is the equality with the already constructed real
minimum-norm selection, rotated by the complex graph isomorphism.
It is linear in the potential. All its high-order bounds use the
terminal line and the energy alone.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Propagator.StripProfile (traceDegree)
open Band (Scales density)

variable {α ε R s δ k e L μ f η r₀ : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)
    {S : Schedule s 0 δ}
    {U : Graph (density φ) →L[ℝ] Graph (density φ)} {Y : Graph (density φ)}
    (v : Window (density φ) (α-1) R L μ f k η r₀ e S U Y)
    {N N' X X' : Course ε M s}

def LowInitial (N X : Course ε M s) : Prop :=
  w.embed M (extend X s) = v.fullPath σ w.bump.profile
    (embed_integrable w (v.join.1.trans v.join.2) N) s

theorem low_initial_sub (h : LowInitial w σ v N X) (h' : LowInitial w σ v N' X') :
    LowInitial w σ v (N-N') (X-X') := by
  unfold LowInitial at *
  rw [extend_sub,Pi.sub_apply,map_sub,h,h']
  symm
  apply moving_initial_sub
  intro r
  simp only [extend_sub,Pi.sub_apply,map_sub]

theorem low_initial_odd (h : LowInitial w σ v N X) (he : EvenPotential N) :
    OddGraph (w.embed M (extend X s)) := by
  unfold LowInitial at h
  rw [h]
  exact moving_initial_odd σ w.bump.profile v _ (even_forcing w he)

omit [IsProbabilityMeasure (density φ)] in
theorem response_solves_for (hs : s ≤ 0) (h : IsResponse w S k N X)
    {G : ℝ → Jet (domain ε) M} (hG : EqOn (extend N) G (Icc s 0)) :
    Propagator.Solves (w.jetField S M k) (StripProfile.jetForcing S k G)
      s 0 s (extend X s) (extend X) := by
  have hF : ContinuousOn (StripProfile.jetForcing S k G) (Icc s 0) :=
    (forcing_continuousOn S k N).congr (fun _ hr => by
      rw [StripProfile.jetForcing,StripProfile.jetForcing,hG hr])
  have hX (r : ℝ) (hr : r ∈ Icc s 0) :
      HasDerivWithinAt (extend X) (w.jetField S M k r (extend X r) +
        StripProfile.jetForcing S k G r) (Icc s 0) r := by
    rw [StripProfile.jetForcing,← hG hr]
    exact h r hr
  have hA := w.jetField_continuousOn S M k
  have ht := left_mem_Icc.mpr hs
  have he := solve_unique hA hF ht hX rfl
  exact (solve_solves hA hF ht (extend X s)).congr ht he.symm

theorem low_solution_eq (h : LowInitial w σ v N X) (he : IsResponse w S k N X) :
    EqOn (fun r => w.embed M (extend X r))
      (v.fullPath σ w.bump.profile (embed_integrable w (v.join.1.trans v.join.2) N))
      (Icc s 0) := by
  have hs := v.join.1.trans v.join.2
  have hN := embed_integrable w hs N
  have hx := response_solves_for w hs he (G := extend N) (fun _ _ => rfl)
  have hg := w.jet_solution σ S hx
  unfold LowInitial at h
  rw [h] at hg
  obtain ⟨_,_,hu⟩ := S.graph_ivp σ w.bump.profile v.freq.1.le hN (left_mem_Icc.mpr hs)
    (v.fullPath σ w.bump.profile hN s)
  exact (hu _ hg).symm.trans (hu _ (v.fullPath_solves σ w.bump.profile hN))

/-- Each desired initial order has its own uniform power of Q. The
bound uses the actual energy, so a zero initial graph lifts to zero. -/
theorem moving_trace (m n : ℕ) :
    ∀ᶠ L : ℝ in atTop, let Q := scaleQ L
      ∀ {s e f k r₀ : ℝ} {S : Schedule s 0 ((Q^3)⁻¹)}
        {U : Graph (density φ) →L[ℝ] Graph (density φ)} {Y : Graph (density φ)}
        (v : Window (density φ) (α-1) R L (scaleMu L) f k (Real.sqrt Q)⁻¹ r₀ e S U Y),
        0-s ≤ Q^2 → (∀ r ∈ Icc s 0, S.lam r + S.shear r ≤ Q^n) →
        ∀ {N : ℝ → FullGraph (density φ)} (hN : IntervalIntegrable N volume s 0),
        ∃ x : Jet (domain ε) m, w.embed m x = v.fullPath σ w.bump.profile hN s ∧
          ‖x‖ ≤ Q^(traceDegree α m n) * ‖v.fullPath σ w.bump.profile hN s‖ := by
  filter_upwards [w.ev_trace_line σ m n] with L htrace
  intro Q s e f k r₀ S U Y v hlen hS N hN
  obtain ⟨c,hc⟩ := v.fullPath_initial σ w.bump.profile hN
  rw [hc]
  exact htrace v hlen hS c

set_option maxHeartbeats 600000 in
/-- Quantitative ultra-low frequency gain. The early potential bound,
including its k=0 convention, is the only input from the source. -/
theorem moving_tiny (n : ℕ) :
    ∀ᶠ L : ℝ in atTop, let Q := scaleQ L
      ∀ {s D f k r₀ h a i P : ℝ} {b c : ℕ} {A : ℕ → ℝ} {S : Schedule s 0 ((Q^3)⁻¹)}
        {U : Graph (density φ) →L[ℝ] Graph (density φ)} {Y : Graph (density φ)}
        (v : Window (density φ) (α-1) R L (scaleMu L) f k (Real.sqrt Q)⁻¹ r₀ (-D) S U Y),
        0-s ≤ Q^2 → (∀ r ∈ Icc s 0, S.lam r + S.shear r ≤ Q^n) →
        -(Q^2) ≤ s → 0 < D → 0 < P → k ≤ Q⁻¹ →
        ∀ {N X : Course ε M s}, MovingSource w L P f Q D h b c k a i A N →
        LowInitial w σ v N X →
        ‖w.embed M (extend X s)‖ ≤ Q^(31*n+201) * k * earlyWeight L Q h D b * i := by
  filter_upwards [tiny_full σ w.bump.profile n,scaleQ_tendsto.eventually_ge_atTop 8,
    eventually_ge_atTop 1] with L ht hq hL
  intro Q s D f k r₀ h a i P b c A S U Y v hlen hS hs hD hp hk N X hN hx
  have hf := v.tuned.pos σ w.bump.profile
  have hQ : 0 < Q := scaleQ_pos L
  have hL₀ := zero_lt_one.trans_le hL
  let ω := earlyWeight L Q h D b
  have hω : 0 < ω := by unfold ω earlyWeight amplitude; positivity
  have hi := hN.1.2.1
  have hI : ∀ᵐ r, r ∈ Icc s (-D) → ‖w.embed M (extend N r)‖ ≤ 2 * ω * i := by
    apply (ae_restrict_iff' measurableSet_Icc).mp
    filter_upwards [MovingSource.early σ hN v.freq.1.le,
      ae_restrict_mem measurableSet_Icc] with r hr hr'
    have hr₀ := Icc_subset_Icc hs v.join.2 hr'
    have hρ : 0 ≤ movingRadius f P Q D r := le_trans (by unfold baseRadius; positivity)
      (movingRadius_bounds hf hp hQ hD (hs.trans v.join.1) hr₀).1
    refine le_trans ?_ hr
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (mul_nonneg hρ v.freq.1.le))
      (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))))
  unfold LowInitial at hx
  rw [hx]
  have hn := embed_integrable w (v.join.1.trans v.join.2) N
  have hz := ht v hk hlen hS hn (by positivity : 0 ≤ 2*ω*i) hI s
    (left_mem_Icc.mpr v.join.1)
  refine hz.trans ?_
  have h₈ : 4 * Real.sqrt 2 ≤ Q := by
    have h₂ : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
    linarith only [h₂,show 8 ≤ Q from hq]
  have hk₀ := v.freq.1
  have hb := mul_le_mul_of_nonneg_right h₈
    (by positivity : 0 ≤ Q^(31*n+200) * k * ω * i)
  rw [show 31*n+201 = (31*n+200)+1 by omega,pow_succ' Q (31*n+200)]
  change 2 * Real.sqrt 2 * Q^(31*n+200) * k * (2*ω*i) ≤ Q * Q^(31*n+200) * k * ω * i
  linarith only [hb]

end GsqgSingular.WeightedStep
