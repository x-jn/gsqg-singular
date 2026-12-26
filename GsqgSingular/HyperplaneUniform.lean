module

public import GsqgSingular.HyperplaneBand
public import GsqgSingular.MonotoneBandFlux

@[expose] public section

/-!
# Uniform operator estimates for the moving strip

The norm of the diagonal form is uniform in frequency. Above any strict
upper cutoff of the unstable band at zero shear there is a uniform
coercivity constant. These two estimates give the high-frequency part of
`ev:select` without an exponential in the size of the generator.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open Set MeasureTheory
open Band (Space Scales Profile formOp)
open GsqgSingular.Propagator

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε a t δ k h B : ℝ}

/-- An upper bound with a single constant independent of both parameters. -/
theorem diagonal_uniform (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k B : ℝ, 0 ≤ k → 0 ≤ B →
      ‖diagonal s p k B‖ ≤ C + 5 / 4 * B := by
  obtain ⟨D, _, hD⟩ := Band.formOp_uniform s p (by norm_num : (2:ℝ) ∈ Icc 0 2)
  obtain ⟨K, _, hK⟩ := Band.formOp_uniform s p (by norm_num : (0:ℝ) ∈ Icc 0 2)
  refine ⟨max 1 (max D K), le_max_left _ _, fun k B hk hB => block_norm ?_ ?_⟩
  · have hd := hD k B hk
    rw [abs_of_nonneg hB] at hd
    exact hd.trans (add_le_add ((le_max_left _ _).trans (le_max_right _ _)) le_rfl)
  · have hd := hK k B hk
    rw [abs_of_nonneg hB] at hd
    exact hd.trans (add_le_add ((le_max_right _ _).trans (le_max_right _ _)) le_rfl)

/-- A spectral gap above a fixed frequency `h`, transported by the ordering
of the forms. No lower bound on the rate of shear decrease is needed here. -/
theorem diagonal_coercive (s : Scales q R ε) (p : Profile ε ν) (hh : Band.kc ν q 0 < h) :
    ∃ c : ℝ, 0 < c ∧ ∀ k B : ℝ, h ≤ k → 0 ≤ B → ∀ X : Pair (Space ν),
      (c + 3 / 4 * B) * ‖X‖ ^ 2 ≤ energy (diagonal s p k B) X := by
  have hh₀ := (Band.kc_nonneg ν q 0).trans_lt hh
  have hD := Band.m_above s p le_rfl hh
  have hK := sub_pos.mpr (Band.L_strict_anti s.exponent hh₀
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1))
  have hq := Band.d_pos s.exponent
  let c := min (Band.m ν q h 0)
    (min (Band.L q h (1/2) - Band.L q h 1) (4 * Band.d q))
  refine ⟨c, by unfold c; positivity, fun k B hk hB X => ?_⟩
  have hd := Band.m_test s p hh₀.le (le_refl 0) (Lp.memLp X.fst)
  have hk' : c * Band.mass ν X.snd ≤ Band.K ν q h 0 X.snd := by
    rcases Band.K_lower s p (Lp.memLp X.snd) hh₀.le (le_refl 0) with hv | hv
    · rw [mul_zero, zero_add] at hv
      exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
        (Band.mass_nonneg _ _)).trans hv
    · rw [mul_zero, zero_add] at hv
      exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
        (Band.mass_nonneg _ _)).trans hv
  have hlo : c * ‖X‖ ^ 2 ≤ energy (diagonal s p h 0) X := by
    rw [WithLp.prod_norm_sq_eq_of_L2, ← Band.mass_space, ← Band.mass_space, mul_add,
      diagonal_energy, Band.block]
    exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Band.mass_nonneg _ _)).trans hd) hk'
  have hstep := diagonal_step s p hh₀.le hk hB X
  rw [sub_zero] at hstep
  rw [add_mul]
  exact (add_le_add hlo le_rfl).trans hstep

/-- Joint bounds for the two operators in `ev:hyper` at bounded frequencies. -/
theorem uniform_bounds (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a t δ k : ℝ} (w : Schedule a t δ) (hk : 0 ≤ k),
      0 < δ → ∀ K D : ℝ, 0 ≤ K → 0 ≤ D →
      (∀ r ∈ Icc a t, w.lam r * k ≤ K) → (∀ r ∈ Icc a t, w.shear r ≤ D) →
      (w.evolution s p hk).Bounds ((1 + K) * (C + 5 / 4 * D)) := by
  obtain ⟨C, hc, h⟩ := diagonal_uniform s p
  refine ⟨C, hc, ?_⟩
  intro a t δ k w hk hδ K D hK hD hl hs
  have h₁ : 1 ≤ 1 + K := le_add_of_nonneg_right hK
  have h₂ : 1 ≤ C + 5 / 4 * D := hc.trans (le_add_of_nonneg_right (by positivity))
  have hH (r : ℝ) (hr : r ∈ Icc a t) :
      ‖(w.evolution s p hk).H r‖ ≤ C + 5 / 4 * D :=
    (h _ _ (mul_nonneg (w.lam_nonneg r hr) hk) (w.shear_nonneg r hr)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hs _ hr) (by norm_num)))
  refine ⟨half_pos hδ, one_le_mul_of_one_le_of_one_le h₁ h₂, ?_, ?_⟩
  · intro r hr
    refine (generator_norm _ (w.lam r * k) _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (w.lam_nonneg _ hr) hk)]
    exact mul_le_mul ((hl _ hr).trans (le_add_of_nonneg_left zero_le_one))
      (hH _ hr) (norm_nonneg _) (zero_le_one.trans h₁)
  · exact fun r hr => (hH r hr).trans (le_mul_of_one_le_left (zero_le_one.trans h₂) h₁)

/-- The forward propagator at high frequencies. The constants are independent
of the harmonic, the schedule, and the length of the time interval. -/
theorem high_flow (s : Scales q R ε) (p : Profile ε ν) (hh : Band.kc ν q 0 < h) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {a t δ k : ℝ} (w : Schedule a t δ) (hk : 0 ≤ k),
      ∀ v ∈ Icc a t, ∀ u ∈ Icc v t, h ≤ w.lam u * k →
      ‖flow (w.evolution s p hk).contA v u‖ ≤
        Real.sqrt ((C + 5 / 4 * w.shear v) / (c + 3 / 4 * w.shear u)) := by
  obtain ⟨c, hc, hlow⟩ := diagonal_coercive s p hh
  obtain ⟨C, hC, hup⟩ := diagonal_uniform s p
  refine ⟨c, C, hc, hC, ?_⟩
  intro a t δ k w hk v hv u hu hκ
  have hb := w.shear_nonneg u ⟨hv.1.trans hu.1, hu.2⟩
  refine Evolution.flow_coercive (S := w.evolution s p hk) (div_nonneg w.rate zero_le_two) hv hu
    (by positivity) (hlow _ _ hκ hb) ?_
  exact energy_upper (hup _ _ (mul_nonneg (w.lam_nonneg _ hv) hk) (w.shear_nonneg _ hv))

/-- At `k > 7/2` the lower bound on the moving wavelength gives a strict
fixed gap above the zero-shear cutoff. -/
theorem high_harmonic (s : Scales q R ε) (p : Profile ε ν)
    {l : ℝ} (hl : 3 / 4 * Band.kc ν q 0 ≤ l) (hk : 7 / 2 < k) :
    2 * Band.kc ν q 0 ≤ l * k := by
  have hc := Band.kc_pos s p le_rfl (Band.Bstar_pos s p)
  have hl₀ : 0 ≤ l := le_trans (by positivity) hl
  linarith only [mul_le_mul_of_nonneg_left hk.le hl₀, hl, hc]

/-- At every high harmonic the whole and late windows may use separate
shear bounds in `Propagator`'s weighted Duhamel estimate. -/
theorem high_windows (s : Scales q R ε) (p : Profile ε ν) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
      ∀ {a t δ k : ℝ} (w : Schedule a t δ) (hk : 0 ≤ k),
      7 / 2 < k → 3 / 4 * Band.kc ν q 0 ≤ w.lam t →
      ∀ e ∈ Icc a t, ∀ D : ℝ, w.shear e ≤ D →
      ∀ v ∈ Icc e t, ∀ u ∈ Icc v t,
        ‖flow (w.evolution s p hk).contA v u‖ ≤ Real.sqrt ((C + 5 / 4 * D) / c) := by
  have h₀ := Band.kc_pos s p le_rfl (Band.Bstar_pos s p)
  obtain ⟨c, C, hc, hC, h⟩ := high_flow s p (h := 2 * Band.kc ν q 0) (by linarith)
  refine ⟨c, C, hc, hC, ?_⟩
  intro a t δ k w hk hk' hl e he D hD v hv u hu
  have hv' := Icc_subset_Icc_left he.1 hv
  have hu' := Icc_subset_Icc_left hv'.1 hu
  have hb : w.shear v ≤ D :=
    (sub_nonneg.mp ((mul_nonneg w.rate (sub_nonneg.mpr hv.1)).trans
      (w.drop _ he _ hv' hv.1))).trans hD
  have hf := hl.trans (w.antitone hu' (right_mem_Icc.mpr (he.1.trans he.2)) hu'.2)
  refine (h w hk v hv' u hu (high_harmonic s p hf hk')).trans (Real.sqrt_le_sqrt ?_)
  have hn := w.shear_nonneg _ hv'
  have hp := w.shear_nonneg _ hu'
  exact div_le_div₀ (by linarith only [hC, hb, hn]) (by linarith only [hb]) hc
    (le_add_of_nonneg_right (by positivity))

end GsqgSingular.Hyperplane
