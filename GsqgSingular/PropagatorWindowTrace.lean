module

public import GsqgSingular.PropagatorNormal
public import GsqgSingular.PropagatorTerminal
public import GsqgSingular.PropagatorTracePower
public import GsqgSingular.HyperplaneFullTrace

@[expose] public section

/-! # The initial line in the two-window problem (ev:trace)

The order-dependent loss is uniform over the entire positive interval
0 < k ≤ 7/2. It applies to every vector of the complex initial line
and hence to every selected trace, including traces of L² sources that
do not have any vertical derivatives.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set Filter MeasureTheory Horizontal.VerticalJet
open Band (Scales density)
open Hyperplane (Graph FullGraph Schedule Window scaleQ scaleMu scaleQ_tendsto
  factor startFactor startFactor_nonneg graphFlat graphFlat_ae junction_losses)

variable {ε α R : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

def traceDegree (α : ℝ) (M n : ℕ) := traceExponent α n 3 * (M+1) + 1 + (30*n+200)

private theorem trace_factor (M n : ℕ) {Q C K k T : ℝ}
    (hα : α < 2) (hQ : 4 ≤ Q) (hC : C ∈ Icc 0 Q) (hK : K ∈ Icc 1 Q)
    (hk : k ∈ Ioc (0:ℝ) (7/2)) (ht : T ∈ Icc 0 (Q^2)) :
    let δ := traceCutoff α n 3 Q
    δ ∈ Ioc 0 1 ∧ Q^n*C*δ^(2-α)*k*T ≤ 1/2 ∧
      (3 + 2*(earlyCost α (Q^n) C δ*k)*T)^(M+1)*K*Q^(30*n+200) ≤
        Q^(traceDegree α M n) := by
  intro δ
  have hq : 0 < Q := by linarith only [hQ]
  have hkt : k*T ∈ Icc 0 (Q^3) := by
    rw [show Q^3 = Q*Q^2 by ring]
    exact ⟨mul_nonneg hk.1.le ht.1,
      mul_le_mul (hk.2.trans (by linarith only [hQ])) ht.2 ht.1 hq.le⟩
  obtain ⟨hδ,hs,hE,hB⟩ := trace_cost n 3 hα hQ (show Q^n ∈ Icc 0 (Q^n) from
    ⟨by positivity,le_rfl⟩) hC hkt
  change 0 ≤ earlyCost α (Q^n) C δ at hE
  have hk₀ := hk.1
  have ht₀ := ht.1
  have h := zero_le_one.trans hK.1
  refine ⟨hδ,by rw [mul_assoc _ k]; exact hs,?_⟩
  rw [← mul_assoc 2, mul_assoc _ k,traceDegree,
    pow_add Q (_ + 1),pow_succ Q (_ * _),pow_mul Q]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) hB _)
    hK.2 h (by positivity)) (by positivity)

theorem ev_trace_line (M n : ℕ) :
    ∀ᶠ L : ℝ in atTop, let Q := scaleQ L
      ∀ {a e t l k r₀ : ℝ} {S : Schedule a t ((Q ^ 3)⁻¹)}
        {P : Graph (density φ) →L[ℝ] Graph (density φ)} {Y : Graph (density φ)}
        (v : Window (density φ) (α-1) R L (scaleMu L) l k (Real.sqrt Q)⁻¹ r₀ e S P Y),
        t - a ≤ Q^2 → (∀ r ∈ Icc a t, S.lam r + S.shear r ≤ Q^n) →
        ∀ c : ℂ, let Z := c • graphFlat σ w.bump.profile (v.normalPath σ w.bump.profile a)
        ∃ x : Jet (domain ε) M, w.embed M x = Z ∧
          ‖x‖ ≤ Q^(traceDegree α M n) * ‖Z‖ := by
  obtain ⟨C,hC,hs⟩ := w.speed_estimate M
  obtain ⟨K,hK,hterm⟩ := w.terminal_trace σ M
  filter_upwards [junction_losses σ w.bump.profile n,scaleQ_tendsto.eventually_ge_atTop 4,
    scaleQ_tendsto.eventually_ge_atTop C,scaleQ_tendsto.eventually_ge_atTop K] with L hu hQ hqC hqK
  intro Q a e t l k r₀ S P Y v hlen hS c Z
  have hq : 0 < Q := Hyperplane.scaleQ_pos L
  obtain ⟨N,hN,_,hJ⟩ := hu S v.freq.1.le v.freq.2 v.join hlen hS
  have hb := startFactor_nonneg hN.pos N
  have hle := le_mul_of_one_le_right (Real.sqrt_nonneg (factor ((Q ^ 3)⁻¹ / 2) N))
    (le_add_of_nonneg_left hb : 1 ≤ startFactor ((Q ^ 3)⁻¹ / 2) N + 1)
  have hD := hle.trans ((le_add_of_nonneg_left hb).trans hJ)
  have hbound (r : ℝ) (hr : r ∈ Icc a v.ending) :
      ‖v.normalPath σ w.bump.profile r‖ ≤ Q^(30*n+200) * ‖v.normalPath σ w.bump.profile a‖ :=
    (v.normalPath_bound σ w.bump.profile hN hr).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  obtain ⟨y,hy,hKy⟩ := hterm (mul_pos (v.tuned.pos σ w.bump.profile) v.freq.1) v.choice
  have hY := v.normalPath_solves σ w.bump.profile
  rw [← hy] at hY
  have hw (r : ℝ) (hr : r ∈ Icc a v.ending) : S.lam r ≤ Q^n ∧ S.shear r ≤ Q^n := by
    have hr' := Icc_subset_Icc_right v.ending_mem.2 hr
    exact ⟨(le_add_of_nonneg_right (S.shear_nonneg _ hr')).trans (hS _ hr'),
      (le_add_of_nonneg_left (S.lam_nonneg _ hr')).trans (hS _ hr')⟩
  have hZ : ∀ᵐ z ∂Band.both (density φ), Z z = c*(orientation z*v.normalPath σ w.bump.profile a z) := by
    filter_upwards [graphFlat_ae σ w.bump.profile (v.normalPath σ w.bump.profile a),
      Lp.coeFn_smul c (graphFlat σ w.bump.profile (v.normalPath σ w.bump.profile a))] with z hf hc
    unfold Z
    rw [hc,Pi.smul_apply,smul_eq_mul,hf]
    rfl
  obtain ⟨hδ,hsmall,hfactor⟩ := trace_factor M n w.upper hQ ⟨hC.le,hqC⟩ ⟨hK,hqK⟩
    v.freq (show v.ending-a ∈ Icc 0 (Q^2) from ⟨sub_nonneg.mpr v.ending_mem.1,
      (sub_le_sub v.ending_mem.2 (le_refl a)).trans hlen⟩)
  obtain ⟨x,hx,hb'⟩ := w.normal_trace (S.restrict le_rfl v.ending_mem.2) σ hs hC.le
    v.freq.1.le v.ending_mem.1 (show 0 ≤ Q^n by positivity) hw hδ hsmall hY hK hKy
    (show 0 ≤ Q^(30*n+200) by positivity) hbound Z c hZ
  exact ⟨x,hx,hb'.trans (mul_le_mul_of_nonneg_right hfactor (norm_nonneg _))⟩

theorem ev_trace (M n : ℕ) :
    ∃ d : ℕ, ∀ᶠ L : ℝ in atTop, let Q := scaleQ L
      ∀ {a e t l k r₀ : ℝ} {S : Schedule a t ((Q ^ 3)⁻¹)}
        {P : Graph (density φ) →L[ℝ] Graph (density φ)} {Y : Graph (density φ)}
        {N : ℝ → FullGraph (density φ)}
        (v : Window (density φ) (α-1) R L (scaleMu L) l k (Real.sqrt Q)⁻¹ r₀ e S P Y),
        t-a ≤ Q^2 → (∀ r ∈ Icc a t, S.lam r + S.shear r ≤ Q^n) →
        ∀ hN : IntervalIntegrable N volume a t,
        ∃ x : Jet (domain ε) M, w.embed M x = v.fullPath σ w.bump.profile hN a ∧
          ‖x‖ ≤ Q^d * ‖v.fullPath σ w.bump.profile hN a‖ := by
  refine ⟨traceDegree α M n,?_⟩
  filter_upwards [w.ev_trace_line σ M n] with L hu
  intro Q a e t l k r₀ S P Y N v hlen hS hN
  obtain ⟨c,hc⟩ := v.fullPath_initial σ w.bump.profile hN
  rw [hc]
  exact hu v hlen hS c

end GsqgSingular.Propagator.StripProfile
