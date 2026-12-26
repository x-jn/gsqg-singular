module

public import GsqgSingular.HyperplaneProjection
public import GsqgSingular.BandRates

@[expose] public section

/-!
# The frozen stable group up to the threshold

A nonnegative Hamiltonian form directly bounds the velocity, including
the zero eigenvalue. A positive lower bound additionally gives uniform
control of the displacement above the threshold.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set GsqgSingular.Propagator
open scoped RealInnerProductSpace
open Band (Space Profile Scales)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : E →L[ℝ] E} {a t r u κ M : ℝ}

theorem norm_sq_le_energy (hH : Symmetric H) (hpos : ∀ x, 0 ≤ energy H x)
    (hM : 0 < M) (hhi : ‖H‖ ≤ M) (x : E) :
    ‖H x‖ ^ 2 ≤ M * energy H x := by
  have h := hpos (M • x - H x)
  have hh := energy_upper hhi (H x)
  unfold energy at h hh ⊢
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    ← hH x (H x), real_inner_self_eq_norm_sq] at h
  apply le_of_mul_le_mul_left _ hM
  linarith only [h,hh]

variable [CompleteSpace E]

theorem stable_flow (J : Rotation E) (κ : ℝ) (hH : Symmetric H)
    (hL : ContinuousOn (fun _ => generator J κ H) (Icc a t))
    (hpos : ∀ x, 0 ≤ energy H x) (hM : 0 < M) (hhi : ‖H‖ ≤ M)
    (hr : r ∈ Icc a t) (hu : u ∈ Icc r t) (x : E) :
    ‖flow hL r u x‖ ≤ (1 + |κ| * M * (u - r)) * ‖x‖ := by
  let S := autonomous J κ hH a t
  have hv (v : ℝ) (hv : v ∈ Icc r t) :
      ‖generator J κ H (flow hL r v x)‖ ≤ |κ| * (M * ‖x‖) := by
    have he : energy H (flow hL r v x) ≤ M * ‖x‖ ^ 2 :=
      (S.flow_energy le_rfl hr hv x).trans (energy_upper hhi x)
    rw [generator_apply, norm_smul, Real.norm_eq_abs, J.norm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    refine (norm_sq_le_energy hH hpos hM hhi _).trans ?_
    rw [mul_pow, sq M, mul_assoc M]
    exact mul_le_mul_of_nonneg_left he hM.le
  have hd := (convex_Icc r t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun v => flow hL r v x) (f' := fun v => generator J κ H (flow hL r v x))
    (fun v hv' => (flow_deriv hL hr x v (Icc_subset_Icc_left hr.1 hv')).mono
      (Icc_subset_Icc_left hr.1)) hv (left_mem_Icc.mpr hr.2) hu
  rw [flow_self hL hr, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.1)] at hd
  refine (norm_le_norm_sub_add (flow hL r u x) x).trans ?_
  linarith only [hd]

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε k : ℝ}

theorem stable_energy (s : Scales q R ε) (p : Profile ε ν) (hk : Band.kc ν q 0 ≤ k)
    (X : Pair (Space ν)) : 0 ≤ energy (diagonal s p k 0) X := by
  rw [diagonal_energy]
  refine le_of_not_gt ?_
  intro h
  exact ((Band.block_negative_iff s p ((Band.kc_nonneg ν q 0).trans hk) le_rfl).mp
    ⟨_, _, Lp.memLp X.fst, Lp.memLp X.snd, h⟩).not_ge hk

/-- The estimate grows at most linearly in elapsed time and is uniform
on each bounded set of stable frequencies. -/
theorem stable_weak (s : Scales q R ε) (p : Profile ε ν) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {k a t : ℝ}, Band.kc ν q 0 ≤ k → k ≤ K →
      ∀ hL : ContinuousOn (fun _ => atFrequency s p k 0) (Icc a t),
      ∀ r ∈ Icc a t, ∀ u ∈ Icc r t, ∀ X,
        ‖flow hL r u X‖ ≤ C * (1 + (u - r)) * ‖X‖ := by
  obtain ⟨M, hM, hm⟩ := diagonal_uniform s p
  have hM₀ := zero_lt_one.trans_le hM
  refine ⟨1 + K * M, le_add_of_nonneg_right (by positivity), ?_⟩
  intro k a t hk hkh hL r hr u hu X
  have hk₀ := (Band.kc_nonneg ν q 0).trans hk
  have hnorm := hm k 0 hk₀ le_rfl
  rw [mul_zero, add_zero] at hnorm
  have hH : Symmetric (diagonal s p k 0) :=
    block_symmetric (Band.formOp_symmetric s p _ _ _) (Band.formOp_symmetric s p _ _ _)
  refine (stable_flow _ _ hH hL (stable_energy s p hk) hM₀ hnorm hr hu X).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [abs_of_nonneg hk₀]
  linarith only [hu.1,mul_nonneg hK hM₀.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkh hM₀.le) (sub_nonneg.mpr hu.1)]

/-- A linear gap for the nonnegative form at distance `δ` above the edge.
Monotonicity transports this bound to every still higher frequency. -/
theorem stable_gap (s : Scales q R ε) (p : Profile ε ν) :
    ∃ c > 0, ∀ δ ∈ Ioc (0:ℝ) 1, Band.kc ν q 0 + δ ≤ R →
      ∀ k ≥ Band.kc ν q 0 + δ, ∀ X : Pair (Space ν),
        c * δ * ‖X‖ ^ 2 ≤ energy (diagonal s p k 0) X := by
  let k₀ := Band.kc ν q 0
  have hk₀ : 0 < k₀ := Band.kc_pos s p le_rfl (Band.Bstar_pos s p)
  let c := min (Band.derivativeLow q R) (Band.floorK q R k₀)
  have hc : 0 < c := lt_min (Band.derivativeLow_pos s) (Band.floorK_pos s hk₀)
  refine ⟨c,hc,?_⟩
  intro δ hδ hR k hk X
  let j := k₀ + δ
  have hj : k₀ ≤ j := le_add_of_nonneg_right hδ.1.le
  have hj₀ := hk₀.le.trans hj
  have hB : (0:ℝ) ∈ Icc 0 (Band.Bstar ν q) := ⟨le_rfl, (Band.Bstar_pos s p).le⟩
  have hd : c * δ ≤ Band.m ν q j 0 := by
    have h := (Band.m_frequency s p (Band.shear_range s p hB) hk₀.le hj hR).1
    rw [Band.kc_root s p hB, sub_zero] at h
    have hpow := (Band.frequency_power s hk₀ le_rfl hj hR).1
    rw [show j - k₀ = δ from add_sub_cancel_left _ _] at hpow
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hδ.1.le).trans ?_
    rw [Band.derivativeLow, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hpow (Band.slope_pos s.exponent R).le).trans h
  have hl : c * δ ≤ Band.Klo q R j 0 := by
    refine (mul_le_of_le_one_right hc.le hδ.2).trans ((min_le_right _ _).trans ?_)
    rw [Band.Klo, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk₀.le hj 2)
      (Band.oddLow_pos s.exponent s.Rpos).le
  have hm := Band.m_test s p hj₀ (le_refl 0) (Lp.memLp X.fst)
  have hK := Band.K_coercive s p (Lp.memLp X.snd) ⟨hj₀,hR⟩ (le_refl 0)
  have hstep := diagonal_step s p hj₀ hk (le_refl 0) X
  rw [sub_self, mul_zero, zero_mul, add_zero] at hstep
  refine le_trans ?_ hstep
  rw [WithLp.prod_norm_sq_eq_of_L2, ← Band.mass_space, ← Band.mass_space, mul_add,
    diagonal_energy, Band.block]
  exact add_le_add ((mul_le_mul_of_nonneg_right hd (Band.mass_nonneg _ _)).trans hm)
    ((mul_le_mul_of_nonneg_right hl (Band.mass_nonneg _ _)).trans hK)

theorem stable_strong (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C > 0, ∀ δ ∈ Ioc (0:ℝ) 1, Band.kc ν q 0 + δ ≤ R →
      ∀ k ≥ Band.kc ν q 0 + δ, ∀ {a t : ℝ},
        ∀ hL : ContinuousOn (fun _ => atFrequency s p k 0) (Icc a t),
        ∀ r ∈ Icc a t, ∀ u ∈ Icc r t, ‖flow hL r u‖ ≤ C / Real.sqrt δ := by
  obtain ⟨M, hM, hhi⟩ := diagonal_uniform s p
  obtain ⟨c, hc, hlo⟩ := stable_gap s p
  have hm := zero_lt_one.trans_le hM
  refine ⟨Real.sqrt (M / c), by positivity, ?_⟩
  intro δ hδ hR k hk a t hL r hr u hu
  have hk' := ((Band.kc_nonneg ν q 0).trans (le_add_of_nonneg_right hδ.1.le)).trans hk
  have hnorm := hhi k 0 hk' le_rfl
  rw [mul_zero, add_zero] at hnorm
  have hH : Symmetric (diagonal s p k 0) :=
    block_symmetric (Band.formOp_symmetric s p _ _ _) (Band.formOp_symmetric s p _ _ _)
  let S := autonomous (pairRotation _) k hH a t
  have he := Evolution.flow_coercive (S := S) le_rfl hr hu (mul_pos hc hδ.1)
    (hlo δ hδ hR k hk) (energy_upper hnorm)
  rw [div_mul_eq_div_div, Real.sqrt_div (div_nonneg hm.le hc.le)] at he
  exact he

end GsqgSingular.Hyperplane
