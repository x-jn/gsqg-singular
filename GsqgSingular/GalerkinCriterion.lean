/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GalerkinConvergence
public import GsqgSingular.Local

@[expose] public section

/-!
# A fixed-datum Galerkin criterion for finite lifespan

If the energy of order four stays bounded along a family of Galerkin
solutions, all higher energies stay bounded by Gronwall. Conversely, if the
classical solution exists on the closed interval, use the energy of that
solution to set a fixed positive step. At the start of each step the
truncated energies converge. The cubic estimate handles all large cutoffs
and the remaining finitely many continuous energies are bounded.

The family is arbitrary throughout. In particular no uniqueness assumption
for the projected dynamics is needed.
-/

noncomputable section
open Set Filter Topology

namespace GsqgSingular.Galerkin

variable {α S r d P : ℝ} {f : Field} {θ : Path} {u : Velocity}
  {a : ℕ → Orbit} {N : ℕ} {c : Coeff} {v : Orbit}

theorem Truncated.restrict (h : Truncated α S N c v) (hrS : r ≤ S) :
    Truncated α r N c v := by
  have hsub : Icc 0 r ⊆ Icc 0 S := Icc_subset_Icc_right hrS
  exact ⟨h.initial, fun t ht => h.supported t (hsub ht), fun t ht => h.symm t (hsub ht),
    fun t ht k => (h.deriv t (hsub ht) k).mono hsub⟩

/-- Only one order is required, uniformly in time and resolution. -/
def BoundedH4 (S : ℝ) (a : ℕ → Orbit) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, ∀ t ∈ Icc 0 S, hsEnergy 4 (a N t) ≤ C

theorem bounds_of_h4 (hα : 1 < α) (hu : α ≤ 2) (hf : SmoothPeriodic f)
    (ht : ∀ N, Truncated α S N (fourier f) (a N)) (hb : BoundedH4 S a) :
    Bounds S a := by
  obtain ⟨C, hC⟩ := hb
  intro m
  let K := energyFactor m * Real.sqrt C
  have hn : 0 ≤ K := mul_nonneg (energyFactor_pos m).le (Real.sqrt_nonneg _)
  refine ⟨hsEnergy m (fourier f) * Real.exp (S * K), fun N t h => ?_⟩
  have hd (x : ℝ) (hx : x ∈ Ioo 0 t) :
      ∃ d, HasDerivAt (fun s => hsEnergy m (a N s)) d x ∧ d ≤ K * hsEnergy m (a N x) := by
    have hxS : x ∈ Ioo 0 S := ⟨hx.1, hx.2.trans_le h.2⟩
    have hx' := Ioo_subset_Icc_self hxS
    refine ⟨_, ((ht N).energy_deriv m hx').hasDerivAt (Icc_mem_nhds hxS.1 hxS.2),
      ((ht N).energy_differential hα hu m hx').trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hC N x hx')) (energyFactor_pos m).le) (energy_nonneg _ _)
  have hg := Lifetime.gronwall h.1 (((ht N).energy_continuous m).mono (Icc_subset_Icc_right h.2))
    (continuousOn_const (c := K)) hd
  rw [(ht N).initial, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hg
  exact hg.trans (mul_le_mul (project_energy_le N m (Wiener.summable_hs hf m))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h.2 hn))
    (Real.exp_pos _).le (energy_nonneg _ _))

/-- Pointwise convergence of the actual energies, assuming all orders
uniformly bounded on the interval. -/
theorem energy_convergence (hα : 1 < α) (hu : α ≤ 2) (hθ : Solves α f S θ u)
    (ht : ∀ N, Truncated α S N (fourier f) (a N)) (hb : Bounds S a)
    (m : ℕ) {t : ℝ} (h : t ∈ Icc 0 S) :
    Tendsto (fun N => hsEnergy m (a N t)) atTop (𝓝 (hsEnergy m (fourier (θ t)))) := by
  obtain ⟨C, hc, hC⟩ := uniform_rapid ht hb (2 * m + 4)
  obtain ⟨D, _, hD⟩ := uniform_rapid ht hb 0
  simp only [pow_zero, one_mul] at hD
  refine tendsto_tsum_of_dominated_convergence
    (f := fun N k => hsWeight m k * ‖a N t k‖ ^ 2)
    (g := fun k => hsWeight m k * ‖fourier (θ t) k‖ ^ 2)
    ((Decay.summable_plane.mul_left C).mul_right D)
    (fun k => tendsto_const_nhds.mul ((coefficient_convergence hα hu hθ ht hb h k).norm.pow 2))
    (Eventually.of_forall fun N k => ?_)
  have h1 : hsWeight m k * ‖a N t k‖ ≤ C * (1 / Decay.weight k ^ 4) := by
    refine (mul_le_mul_of_nonneg_right (Rate.weight_le m k) (norm_nonneg _)).trans ?_
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos (Decay.weight_pos k) _)]
    calc
      _ = Decay.weight k ^ (2 * m + 4) * ‖a N t k‖ := by rw [pow_add]; ring
      _ ≤ C := hC N t h k
  have hw : 0 ≤ hsWeight m k := by unfold hsWeight; positivity
  rw [Real.norm_of_nonneg (mul_nonneg hw (sq_nonneg _)), sq, ← mul_assoc]
  exact mul_le_mul h1 (hD N t h k) (norm_nonneg _) ((mul_nonneg hw (norm_nonneg _)).trans h1)

/-- The low-order cubic estimate can be restarted at an arbitrary time.
No restarted initial datum needs to be synthesized. -/
theorem Truncated.restart_low (hα : 1 < α) (hu : α ≤ 2) (h : Truncated α S N c v)
    (hp : 0 < P) (hr : 0 ≤ r) (hi : hsEnergy 4 (v r) ≤ P ^ 2)
    {t : ℝ} (ht : t ∈ Icc r S) (ht' : t - r ≤ commonTime P) :
    hsEnergy 4 (v t) ≤ 3 * P ^ 2 := by
  let E := fun s => hsEnergy 4 (v (r + s))
  have hmap : MapsTo (fun s => r + s) (Icc 0 (S - r)) (Icc 0 S) := by
    intro s hs
    exact ⟨add_nonneg hr hs.1, by dsimp; linarith [hs.2]⟩
  have he : ContinuousOn E (Icc 0 (S - r)) :=
    (h.energy_continuous 4).comp (continuousOn_const.add continuousOn_id) hmap
  have hd (s : ℝ) (hs : s ∈ Ioo 0 (S - r)) :
      ∃ d, HasDerivAt E d s ∧ d ≤ energyFactor 4 * Real.sqrt (E s) * E s := by
    have h' : r + s ∈ Ioo 0 S := ⟨add_pos_of_nonneg_of_pos hr hs.1, by linarith [hs.2]⟩
    have h'' := Ioo_subset_Icc_self h'
    refine ⟨_, ?_, h.energy_differential hα hu 4 h''⟩
    have he' := (h.energy_deriv 4 h'').hasDerivAt (Icc_mem_nhds h'.1 h'.2)
    simpa only [Function.comp_def, mul_one] using he'.comp s ((hasDerivAt_id' s).const_add r)
  have hi' : E 0 ≤ P ^ 2 := by simpa only [E, add_zero] using hi
  have ht'' : t - r ∈ Icc 0 (S - r) := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 _⟩
  simpa only [E, add_sub_cancel] using cubic_bound hp (energyFactor_pos 4) he
    (fun _ _ => energy_nonneg 4 _) hi' hd ht'' ht'

private theorem bounded_finite_exceptions (ht : ∀ N, Truncated α S N (fourier f) (a N))
    (hd : d ∈ Icc 0 S) {B : ℝ}
    (he : ∀ᶠ N in atTop, ∀ t ∈ Icc 0 d, hsEnergy 4 (a N t) ≤ B) :
    BoundedH4 d a := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 he
  have h (N : ℕ) : ∃ C : ℝ, ∀ t ∈ Icc 0 d, hsEnergy 4 (a N t) ≤ C := by
    obtain ⟨t, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hd.1)
      (((ht N).energy_continuous 4).mono (Icc_subset_Icc_right hd.2))
    exact ⟨_, fun _ h' => hmax h'⟩
  choose C hC using h
  obtain ⟨D, hD⟩ := ((Finset.range M).finite_toSet.image C).bddAbove
  refine ⟨max B D, fun N t h' => ?_⟩
  rcases le_or_gt M N with hN | hN
  · exact (hM N hN t h').trans (le_max_left _ _)
  · have hND : C N ≤ D := hD ⟨N, Finset.mem_range.mpr hN, rfl⟩
    exact (hC N t h').trans (hND.trans (le_max_right _ _))

private theorem advance_h4 (hα : 1 < α) (hu : α ≤ 2) (hf : SmoothPeriodic f)
    (hθ : Solves α f S θ u) (ht : ∀ N, Truncated α S N (fourier f) (a N))
    (hp : 0 < P) (hP : ∀ t ∈ Icc 0 S, hsEnergy 4 (fourier (θ t)) < P ^ 2)
    (hr : r ∈ Icc 0 d) (hd : d ≤ S) (hstep : d - r ≤ commonTime P)
    (hb : BoundedH4 r a) : BoundedH4 d a := by
  have hrS := hr.2.trans hd
  have hi : ∀ᶠ N in atTop, hsEnergy 4 (a N r) ≤ P ^ 2 := by
    have hP' := hP r ⟨hr.1, hrS⟩
    rcases hr.1.eq_or_lt with he | hr'
    · subst r
      rw [hθ.initial] at hP'
      apply Eventually.of_forall
      intro N
      rw [(ht N).initial]
      exact (project_energy_le N 4 (Wiener.summable_hs hf 4)).trans hP'.le
    · have ht' := fun N => (ht N).restrict hrS
      have hconv := energy_convergence hα hu (Lifetime.restrict hθ hr' hrS) ht'
        (bounds_of_h4 hα hu hf ht' hb) 4 (right_mem_Icc.mpr hr.1)
      exact (hconv.eventually (gt_mem_nhds hP')).mono fun _ hx => le_of_lt hx
  obtain ⟨C, hC⟩ := hb
  apply bounded_finite_exceptions ht ⟨hr.1.trans hr.2, hd⟩ (B := max C (3 * P ^ 2))
  filter_upwards [hi] with N hN
  intro t h
  rcases le_total t r with htr | htr
  · exact (hC N t ⟨h.1, htr⟩).trans (le_max_left _ _)
  · exact ((ht N).restart_low hα hu hp hr.1 hN ⟨htr, h.2.trans hd⟩
      ((sub_le_sub_right h.2 _).trans hstep)).trans (le_max_right _ _)

/-- Smooth existence forces control of every Galerkin family throughout
the given interval, even if it is longer than the initial common time. -/
theorem h4_of_solves (hα : 1 < α) (hu : α ≤ 2) (hθ : Solves α f S θ u)
    (ht : ∀ N, Truncated α S N (fourier f) (a N)) : BoundedH4 S a := by
  have h0 := hθ.positive.le
  have hf : SmoothPeriodic f := hθ.initial ▸ Lifetime.slice hθ (left_mem_Icc.mpr h0)
  obtain ⟨s, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h0)
    (hθ.hs_continuous 4)
  let P := Real.sqrt (hsEnergy 4 (fourier (θ s)) + 1)
  have hpos := add_pos_of_nonneg_of_pos (energy_nonneg 4 (fourier (θ s))) one_pos
  have hp : 0 < P := Real.sqrt_pos.mpr hpos
  have hP (t) (h : t ∈ Icc 0 S) : hsEnergy 4 (fourier (θ t)) < P ^ 2 := by
    rw [show P ^ 2 = _ from Real.sq_sqrt hpos.le]
    exact (hmax h).trans_lt (lt_add_one _)
  have he (n : ℕ) : ∀ d ∈ Icc 0 S, d ≤ n * commonTime P → BoundedH4 d a := by
    induction n with
    | zero =>
      intro d hd hd'
      simp only [Nat.cast_zero, zero_mul] at hd'
      refine ⟨hsEnergy 4 (fourier f), fun N t h => ?_⟩
      rw [le_antisymm (h.2.trans hd') h.1, (ht N).initial]
      exact project_energy_le N 4 (Wiener.summable_hs hf 4)
    | succ n ih =>
      intro d hd hd'
      rw [Nat.cast_succ, add_mul, one_mul] at hd'
      let r := max 0 (d - commonTime P)
      have hδ := commonTime_pos hp
      have hr : r ∈ Icc 0 d := ⟨le_max_left _ _, max_le hd.1 (sub_le_self _ hδ.le)⟩
      have hl : d - r ≤ commonTime P := by linarith [show d - commonTime P ≤ r from le_max_right _ _]
      have hu' : r ≤ n * commonTime P := max_le (by positivity) (sub_le_iff_le_add.mpr hd')
      exact advance_h4 hα hu hf hθ ht hp hP hr hd.2 hl (ih r ⟨hr.1, hr.2.trans hd.2⟩ hu')
  obtain ⟨n, hn⟩ := exists_nat_gt (S / commonTime P)
  exact he n S (right_mem_Icc.mpr h0) ((div_lt_iff₀ (commonTime_pos hp)).mp hn).le

/-- The criterion for one and the same smooth initial datum and an arbitrary
choice of its Fourier truncations. -/
theorem existsThrough_iff_h4 (hα : 1 < α) (hu : α ≤ 2) (hS : 0 < S)
    (hf : SmoothPeriodic f) (ht : ∀ N, Truncated α S N (fourier f) (a N)) :
    ExistsThrough α f S ↔ BoundedH4 S a := by
  constructor
  · rintro ⟨θ, u, hθ⟩
    exact h4_of_solves hα hu hθ ht
  · intro hb
    obtain ⟨b, hi, hs, hr, ho⟩ := limit_exists hu hS ht (bounds_of_h4 hα hu hf ht hb)
    exact existsThrough_of_modes hu hS hf hi hs hr ho

/-- Convergence of every derivative on an arbitrary smooth closed interval.
The cutoff family needs no a priori bound as an additional hypothesis. -/
theorem jet_convergence_on_closed (hα : 1 < α) (hu : α ≤ 2) (hθ : Solves α f S θ u)
    (ht : ∀ N, Truncated α S N (fourier f) (a N)) (m n : ℕ) :
    let b : Orbit := fun t => fourier (θ t)
    (∃ B : Mode → ℝ, Summable B ∧ ∀ N, ∀ t ∈ Icc 0 S, ∀ k,
      ‖jetError m n S (a N) b t k‖ ≤ B k) ∧
    TendstoUniformlyOn (fun N t => ∑' k, jetError m n S (a N) b t k)
      (fun _ => 0) atTop (Icc 0 S) := by
  have hf : SmoothPeriodic f := hθ.initial ▸ Lifetime.slice hθ (left_mem_Icc.mpr hθ.positive.le)
  exact jet_convergence hα hu hθ ht (bounds_of_h4 hα hu hf ht (h4_of_solves hα hu hθ ht)) m n

/-- A genuine finite lifetime entails a large truncated energy at a *single*
time common to every sufficiently large resolution. That time can be chosen
arbitrarily close to the lifetime, from below. -/
theorem large_before_blowup {T s : ℝ} (hα : 1 < α) (hu : α ≤ 2)
    (hb : BlowupAt α T f) (hTS : T ≤ S) (ht : ∀ N, Truncated α S N (fourier f) (a N))
    (hs : s < T) (M : ℝ) :
    ∃ t ∈ Ioo (max 0 s) T, ∀ᶠ N in atTop, M < hsEnergy 4 (a N t) := by
  obtain ⟨θ, u, hm, _, _, _, _, hl⟩ := Wiener.consequences hα hu hb
  obtain ⟨t, h, hM⟩ := hl s hs (Real.sqrt M)
  have hp := (le_max_left _ _).trans_lt h.1
  have hsol := hm.solves t hp (((ENNReal.ofReal_lt_ofReal_iff hb.2.1).mpr h.2).trans_eq
    hb.2.2.1.symm)
  have ht' := fun N => (ht N).restrict (h.2.le.trans hTS)
  have hconv := energy_convergence hα hu hsol ht'
    (bounds_of_h4 hα hu hb.1.regular ht' (h4_of_solves hα hu hsol ht'))
    4 (right_mem_Icc.mpr hp.le)
  have hM' : M < hsEnergy 4 (fourier (θ t)) :=
    lt_of_not_ge fun hge => (Real.sqrt_le_sqrt hge).not_gt hM
  exact ⟨t, h, hconv.eventually (lt_mem_nhds hM')⟩

/-- An equivalent failure criterion for fixed data and any family of exact
truncations. The threshold precedes the choice of time, which precedes the
cutoff tail. -/
theorem not_existsThrough_iff_large (hα : 1 < α) (hu : α ≤ 2) (hS : 0 < S)
    (hf : Datum f) (ht : ∀ N, Truncated α S N (fourier f) (a N)) :
    (¬ ExistsThrough α f S) ↔
      ∀ M : ℝ, ∃ t ∈ Ioo 0 S, ∀ᶠ N in atTop, M < hsEnergy 4 (a N t) := by
  constructor
  · intro h M
    obtain ⟨T, hTS, hb⟩ := Lifetime.blowup_at_of_le (localTheory hα hu) hf
      (Lifetime.lifetime_le_of_not_closed hS h)
    obtain ⟨t, h, h'⟩ := large_before_blowup hα hu hb hTS ht hb.2.1 M
    exact ⟨t, ⟨(le_max_left _ _).trans_lt h.1, h.2.trans_le hTS⟩, h'⟩
  · intro h hex
    obtain ⟨C, hC⟩ := (existsThrough_iff_h4 hα hu hS hf.regular ht).mp hex
    obtain ⟨t, hh, h'⟩ := h C
    obtain ⟨N, hN⟩ := h'.exists
    exact hN.not_ge (hC N t (Ioo_subset_Icc_self hh))

/-- The finite order-α Wiener functional appearing in the energy inequality. -/
def truncatedWiener (α : ℝ) (N : ℕ) (c : Coeff) : ℝ :=
  ∑ k ∈ box N, freq k ^ α * ‖c k‖

theorem Supported.control_eq (hv : Supported N c) (α : ℝ) :
    control α c = truncatedWiener α N c :=
  tsum_eq_sum fun k hk => by simp [hv k hk]

theorem Truncated.wiener_continuous (h : Truncated α S N c v) :
    ContinuousOn (fun t => truncatedWiener α N (v t)) (Icc 0 S) := by
  refine continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ?_
  exact ContinuousOn.norm (fun t ht => (h.deriv t ht k).continuousWithinAt)

theorem Truncated.wiener_integrable (h : Truncated α S N c v) (hS : 0 ≤ S) :
    IntervalIntegrable (fun t => truncatedWiener α N (v t)) MeasureTheory.volume 0 S := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hS]
  exact h.wiener_continuous

/-- Each smooth finite truncation obeys Gronwall with an ordinary integral
of the finite sum, including at resolutions where the datum projects to zero. -/
theorem Truncated.energy_of_integral (hα : 1 < α) (hu : α ≤ 2)
    (hf : SmoothPeriodic f) (h : Truncated α S N (fourier f) v)
    {C : ℝ} (hC : (∫ x in (0 : ℝ)..S, truncatedWiener α N (v x)) ≤ C)
    (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    hsEnergy m (v t) ≤ hsEnergy m (fourier f) * Real.exp (4 ^ m * C) := by
  have hd (x : ℝ) (hx : x ∈ Ioo 0 t) :
      ∃ d, HasDerivAt (fun r => hsEnergy m (v r)) d x ∧
        d ≤ 4 ^ m * truncatedWiener α N (v x) * hsEnergy m (v x) := by
    have hxS : x ∈ Ioo 0 S := ⟨hx.1, hx.2.trans_le ht.2⟩
    have hx' := Ioo_subset_Icc_self hxS
    have hs := h.supported x hx'
    rw [← hs.control_eq]
    exact ⟨_, (h.energy_deriv m hx').hasDerivAt (Icc_mem_nhds hxS.1 hxS.2),
      (le_abs_self _).trans (abs_energyRate_le hα hu m hs.moments (h.symm x hx'))⟩
  have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have hg := Lifetime.gronwall (g := fun x => 4 ^ m * truncatedWiener α N (v x))
    ht.1 ((h.energy_continuous m).mono hsub)
    ((continuousOn_const (c := (4 : ℝ) ^ m)).mul (h.wiener_continuous.mono hsub)) hd
  have hi : (∫ x in (0 : ℝ)..t, truncatedWiener α N (v x)) ≤ C := by
    refine (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_
      (h.wiener_integrable (ht.1.trans ht.2))).trans hC
    exact Eventually.of_forall fun _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (Wiener.power_nonneg _ k) (norm_nonneg _)
  rw [h.initial, intervalIntegral.integral_const_mul] at hg
  exact hg.trans (mul_le_mul (project_energy_le N m (Wiener.summable_hs hf m))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi (by positivity)))
    (Real.exp_pos _).le (energy_nonneg _ _))

/-- Smooth solvability is equivalent to uniform boundedness of ordinary
time integrals of the order-α Wiener functional for the truncations. -/
theorem existsThrough_iff_integral (hα : 1 < α) (hu : α ≤ 2) (hS : 0 < S)
    (hf : SmoothPeriodic f) (ht : ∀ N, Truncated α S N (fourier f) (a N)) :
    ExistsThrough α f S ↔
      ∃ C : ℝ, ∀ N, (∫ x in (0 : ℝ)..S, truncatedWiener α N (a N x)) ≤ C := by
  rw [existsThrough_iff_h4 hα hu hS hf ht]
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨∫ _ in (0 : ℝ)..S, Wiener.embedding * Real.sqrt B, fun N => ?_⟩
    refine intervalIntegral.integral_mono_on hS.le ((ht N).wiener_integrable hS.le)
      intervalIntegrable_const (fun x hx => ?_)
    have hs := (ht N).supported x hx
    rw [← hs.control_eq]
    exact (Wiener.le_h4 hα hu (hs.hs_summable 4)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hB N x hx)) Wiener.embedding_pos.le)
  · rintro ⟨C, hC⟩
    exact ⟨_, fun N _ h => (ht N).energy_of_integral hα hu hf (hC N) 4 h⟩

/-- For a fixed datum there is a dichotomy: either the integrals are
bounded, or they diverge to positive infinity along the full sequence. -/
theorem not_existsThrough_iff_integral_tendsto (hα : 1 < α) (hu : α ≤ 2) (hS : 0 < S)
    (hf : Datum f) (ht : ∀ N, Truncated α S N (fourier f) (a N)) :
    (¬ ExistsThrough α f S) ↔
      Tendsto (fun N => ∫ x in (0 : ℝ)..S, truncatedWiener α N (a N x)) atTop atTop := by
  constructor
  · intro h
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨t, hh, h'⟩ := (not_existsThrough_iff_large hα hu hS hf ht).mp h
      (hsEnergy 4 (fourier f) * Real.exp (4 ^ 4 * M))
    filter_upwards [h'] with N hN
    exact le_of_not_gt fun hle => hN.not_ge
      ((ht N).energy_of_integral hα hu hf.regular hle.le 4 (Ioo_subset_Icc_self hh))
  · intro h hex
    obtain ⟨C, hC⟩ := (existsThrough_iff_integral hα hu hS hf.regular ht).mp hex
    obtain ⟨N, hN⟩ := (tendsto_atTop.1 h (C + 1)).exists
    exact (lt_add_one C).not_ge (hN.trans (hC N))

end GsqgSingular.Galerkin
