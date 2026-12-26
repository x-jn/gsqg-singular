/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.PropagatorWindowTrace

@[expose] public section

/-!
# A single scale threshold for all orders of the initial line

The speed and frozen-trace constants can be large at high orders.
For the derivative argument only, replace Q by a fixed integer power
of Q which majorizes these constants for every Q at least four. The
bound for the energy path still uses the original Q. This leaves only
the junction estimate in the choice of the lower scale threshold.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Horizontal.VerticalJet Propagator Hyperplane
open Propagator.StripProfile (trace_cost traceCutoff traceExponent earlyCost orientation)
open Band (density Scales)

theorem normal_budget {α C K : ℝ} (m n : ℕ)
    (hα : α < 2) (hC : 0 ≤ C) (hK : 1 ≤ K) :
    ∃ d : ℕ, ∀ Q : ℝ, 4 ≤ Q → ∀ {k T : ℝ},
      k ∈ Ioc (0:ℝ) (7/2) → T ∈ Icc 0 (Q^2) →
      ∃ δ ∈ Ioc (0:ℝ) 1, Q^n*C*δ^(2-α)*k*T ≤ 1/2 ∧
        (3+2*(earlyCost α (Q^n) C δ*k)*T)^(m+1)*K*Q^(30*n+200) ≤ Q^d := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (max C K) (show 1 < (4:ℝ) by norm_num)
  refine ⟨(r+1)*(traceExponent α n 3 * (m+1) + 1)+(30*n+200),?_⟩
  intro Q hQ k T hk hT
  have hq : 1 ≤ Q := by linarith only [hQ]
  have hq₀ : 0 < Q := zero_lt_one.trans_le hq

  let P := Q^(r+1)
  have hqp : Q ≤ P := (pow_one Q).symm.le.trans (pow_le_pow_right₀ hq (by omega))
  have hp : 4 ≤ P := hQ.trans hqp
  have hp₀ := hq₀.trans_le hqp
  have hb : max C K ≤ P := hr.le.trans
    ((pow_le_pow_left₀ (by norm_num) hQ r).trans (pow_le_pow_right₀ hq (by omega)))
  have hkt : k*T ∈ Icc 0 (P^3) := by
    rw [show P^3 = P*P^2 by ring]
    exact ⟨mul_nonneg hk.1.le hT.1,mul_le_mul (hk.2.trans (by linarith only [hp]))
      (hT.2.trans (pow_le_pow_left₀ hq₀.le hqp _)) hT.1 hp₀.le⟩
  obtain ⟨hδ,hsmall,hE,hfac⟩ := trace_cost n 3 hα hp
    (show Q^n ∈ Icc 0 (P^n) from ⟨by positivity,pow_le_pow_left₀ hq₀.le hqp _⟩)
    ⟨hC,(le_max_left _ K).trans hb⟩ hkt
  let δ := traceCutoff α n 3 P
  change 0 ≤ earlyCost α (Q^n) C δ at hE
  refine ⟨δ,hδ,?_,?_⟩
  · rw [mul_assoc _ k]
    exact hsmall
  have hk₀ := hk.1
  have ht₀ := hT.1
  rw [← mul_assoc 2,mul_assoc _ k,
    pow_add Q ((r+1)*(traceExponent α n 3 * (m+1) + 1)) (30*n+200),
    pow_mul Q (r+1),pow_succ (Q^(r+1)) (traceExponent α n 3 * (m+1)),
    pow_mul (Q^(r+1)) (traceExponent α n 3)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hfac _) ((le_max_right C K).trans hb)
      (zero_le_one.trans hK) (by positivity)) (by positivity)

variable {ε α R : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem ev_trace_uniform (n : ℕ) :
    ∃ d : ℕ → ℕ, ∀ᶠ L : ℝ in atTop, ∀ m : ℕ, let Q := scaleQ L
      ∀ {a e t f k r₀ : ℝ} {S : Schedule a t ((Q^3)⁻¹)}
        {U : Graph (density φ) →L[ℝ] Graph (density φ)} {Y : Graph (density φ)}
        (v : Window (density φ) (α-1) R L (scaleMu L) f k (Real.sqrt Q)⁻¹ r₀ e S U Y),
        t-a ≤ Q^2 → (∀ r ∈ Icc a t, S.lam r + S.shear r ≤ Q^n) →
        ∀ c : ℂ, let Z := c • graphFlat σ w.bump.profile (v.normalPath σ w.bump.profile a)
        ∃ x : Jet (domain ε) m, w.embed m x = Z ∧ ‖x‖ ≤ Q^(d m) * ‖Z‖ := by
  choose C hC hs using fun m => w.speed_estimate m
  choose K hK hterm using fun m => w.terminal_trace σ m
  choose d hd using fun m => normal_budget (C := C m) (K := K m) m n w.upper (hC m).le (hK m)
  refine ⟨d,?_⟩
  filter_upwards [junction_losses σ w.bump.profile n,scaleQ_tendsto.eventually_ge_atTop 4]
    with L hu hQ
  intro m Q a e t f k r₀ S U Y v hlen hS c Z
  have hq : 0 < Q := scaleQ_pos L
  obtain ⟨N,hN,_,hJ⟩ := hu S v.freq.1.le v.freq.2 v.join hlen hS

  have hb := startFactor_nonneg hN.pos N
  have hle := le_mul_of_one_le_right (Real.sqrt_nonneg (factor ((Q ^ 3)⁻¹ / 2) N))
    (le_add_of_nonneg_left hb : 1 ≤ startFactor ((Q ^ 3)⁻¹ / 2) N + 1)
  have hD := hle.trans ((le_add_of_nonneg_left hb).trans hJ)
  have hbound (r : ℝ) (hr : r ∈ Icc a v.ending) :
      ‖v.normalPath σ w.bump.profile r‖ ≤ Q^(30*n+200) * ‖v.normalPath σ w.bump.profile a‖ :=
    (v.normalPath_bound σ w.bump.profile hN hr).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  obtain ⟨y,hy,hKy⟩ := hterm m (mul_pos (v.tuned.pos σ w.bump.profile) v.freq.1) v.choice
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
  obtain ⟨_,hδ,hsmall,hfactor⟩ := hd m Q hQ
    v.freq (show v.ending-a ∈ Icc 0 (Q^2) from ⟨sub_nonneg.mpr v.ending_mem.1,
      (sub_le_sub v.ending_mem.2 (le_refl a)).trans hlen⟩)
  obtain ⟨x,hx,hb'⟩ := w.normal_trace (S.restrict le_rfl v.ending_mem.2) σ (hs m) (hC m).le
    v.freq.1.le v.ending_mem.1 (show 0 ≤ Q^n by positivity) hw hδ hsmall hY (hK m) hKy
    (show 0 ≤ Q^(30*n+200) by positivity) hbound Z c hZ
  exact ⟨x,hx,hb'.trans (mul_le_mul_of_nonneg_right hfactor (norm_nonneg _))⟩

end GsqgSingular.WeightedStep
