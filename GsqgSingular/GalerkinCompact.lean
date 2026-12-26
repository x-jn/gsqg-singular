/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GalerkinDefs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-!
# Compactness of rectangular Fourier truncations

A single ultrafilter on the truncation index, finer than the cofinite filter,
selects limits simultaneously at every mode and every time. Equicontinuity
upgrades these limits to joint convergence as time varies. This avoids a choice
of different subsequences for different derivatives or modes. The derivative
passage uses the mean value inequality on a small convex neighbourhood within
the closed time interval, so it includes the one-sided time equations.
-/

noncomputable section

open Filter Set Topology

namespace GsqgSingular.Galerkin

variable {α S : ℝ} {a₀ : Coeff} {a : ℕ → Orbit}

/-- Each summand is controlled by the true energy of a finite projection. -/
theorem supported_term_le {N : ℕ} {v : Coeff} (hv : Supported N v) (m : ℕ) (k : Mode) :
    hsWeight m k * ‖v k‖ ^ 2 ≤ hsEnergy m v := by
  have hs : Summable (fun j => hsWeight m j * ‖v j‖ ^ 2) :=
    summable_of_ne_finset_zero (s := box N) (fun j hj => by simp [hv j hj])
  exact hs.le_tsum k (fun j _ => by dsimp [hsWeight]; positivity)

private theorem weight_comparison (k : Mode) :
    Decay.weight k ^ 2 ≤ 3 * (1 + freq k ^ 2) := by
  unfold Decay.weight freq
  rw [Real.sq_sqrt (by positivity), ← sq_abs (k.1 : ℝ), ← sq_abs (k.2 : ℝ)]
  nlinarith [sq_nonneg (1 - |(k.1 : ℝ)|), sq_nonneg (1 - |(k.2 : ℝ)|),
    sq_nonneg (|(k.1 : ℝ)| - |(k.2 : ℝ)|)]

/-- Rapid decay at fixed order. The constant is independent of both time and truncation. -/
theorem uniform_rapid (ht : ∀ N, Truncated α S N a₀ (a N)) (hb : Bounds S a) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N, ∀ t ∈ Icc 0 S, ∀ k : Mode, Decay.weight k ^ m * ‖a N t k‖ ≤ C := by
  obtain ⟨B, hB⟩ := hb m
  refine ⟨Real.sqrt (3 ^ m * B), Real.sqrt_nonneg _, fun N t h k => ?_⟩
  have ht' := (supported_term_le ((ht N).supported t h) m k).trans (hB N t h)
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
  calc
    _ ≤ (3 * (1 + freq k ^ 2)) ^ m * ‖a N t k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (weight_comparison k) m)
        (sq_nonneg _)
    _ ≤ 3 ^ m * B := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left ht' (by positivity)

/-- Each fixed mode belongs to all sufficiently large rectangular cutoffs. -/
theorem eventually_in_box (k : Mode) : ∀ᶠ N in atTop, k ∈ box N := by
  filter_upwards [eventually_ge_atTop (max k.1.natAbs k.2.natAbs)] with N h
  unfold box
  apply Finset.mem_product.mpr
  simp only [Finset.mem_Icc]
  omega

/-- Bounded complex coordinates have a simultaneous cluster point for any common
ultrafilter. Values of the path outside the interval remain unconstrained. -/
theorem pointwise_limit (ht : ∀ N, Truncated α S N a₀ (a N)) (hb : Bounds S a)
    (U : Ultrafilter ℕ) :
    ∃ b : Orbit, ∀ t ∈ Icc 0 S, ∀ k, Tendsto (fun N => a N t k) U (𝓝 (b t k)) := by
  classical
  obtain ⟨C, _, hc⟩ := uniform_rapid ht hb 0
  have h (t : ℝ) (k : Mode) :
      ∃ z : ℂ, t ∈ Icc 0 S → Tendsto (fun N => a N t k) U (𝓝 z) := by
    by_cases h' : t ∈ Icc 0 S
    · let f : ℕ → ℂ := fun N => a N t k
      have hmem : (Ultrafilter.map f U : Filter ℂ) ≤ 𝓟 (Metric.closedBall 0 C) := by
        rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
        exact Eventually.of_forall fun N => by
          simpa only [mem_preimage, f, Metric.mem_closedBall, dist_zero_right, pow_zero,
            one_mul] using hc N t h' k
      obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds _ hmem
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun ht' => (h' ht').elim⟩
  choose b hb' using h
  exact ⟨b, fun t ht' k => hb' t k ht'⟩

/-- A pointwise limit of a uniformly Lipschitz family is also the limit with
the observation times varying. -/
theorem joint_limit_of_deriv_bound {U : Filter ℕ} {s : Set ℝ} {x : ℝ}
    {f d : ℕ → ℝ → ℂ} {z : ℂ} {C : ℝ}
    (hs : Convex ℝ s) (hx : x ∈ s)
    (hd : ∀ N, ∀ y ∈ s, HasDerivWithinAt (f N) (d N y) s y)
    (hC : ∀ N, ∀ y ∈ s, ‖d N y‖ ≤ C)
    (hp : Tendsto (fun N => f N x) U (𝓝 z)) :
    Tendsto (fun p : ℕ × ℝ => f p.1 p.2) (U ×ˢ 𝓝[s] x) (𝓝 z) := by
  have hy : Tendsto (Prod.snd : ℕ × ℝ → ℝ) (U ×ˢ 𝓝[s] x) (𝓝 x) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have h₁ : Tendsto (fun p : ℕ × ℝ => C * ‖p.2 - x‖) (U ×ˢ 𝓝[s] x) (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using
      (tendsto_const_nhds (x := C)).mul (hy.sub (tendsto_const_nhds (x := x))).norm
  have h₂ : Tendsto (fun p : ℕ × ℝ => ‖f p.1 x - z‖) (U ×ˢ 𝓝[s] x) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hp.comp tendsto_fst)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h₃ := h₁.add h₂
  rw [add_zero] at h₃
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₃
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  have hm : ∀ᶠ p : ℕ × ℝ in U ×ˢ 𝓝[s] x, p.2 ∈ s :=
    tendsto_snd.eventually (show ∀ᶠ y in 𝓝[s] x, y ∈ s from self_mem_nhdsWithin)
  filter_upwards [hm] with p hp'
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f p.1 x) _).trans
    (add_le_add (hs.norm_image_sub_le_of_norm_hasDerivWithin_le
      (hd p.1) (hC p.1) hx hp') le_rfl)

/-- Passage to the derivative with joint convergence of the approximating
derivatives and pointwise convergence of the functions. -/
theorem deriv_of_joint_limit {U : Filter ℕ} [U.NeBot] {s : Set ℝ} {x : ℝ}
    {f d : ℕ → ℝ → ℂ} {g : ℝ → ℂ} {z : ℂ}
    (hs : Convex ℝ s) (hx : x ∈ s)
    (hd : ∀ N, ∀ y ∈ s, HasDerivWithinAt (f N) (d N y) s y)
    (hp : ∀ y ∈ s, Tendsto (fun N => f N y) U (𝓝 (g y)))
    (hj : Tendsto (fun p : ℕ × ℝ => d p.1 p.2) (U ×ˢ 𝓝[s] x) (𝓝 z)) :
    HasDerivWithinAt g z s x := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp hj ε hε)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp (show {y | Q y} ∈ 𝓝[s] x from hQ)
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, ?_⟩
  intro y hy
  change ‖g y - g x - (y - x) • z‖ ≤ ε * ‖y - x‖
  apply le_of_tendsto (((hp y hy.2).sub (hp x hx)).sub
    (tendsto_const_nhds (x := (y - x) • z))).norm
  filter_upwards [hP] with N hN
  let J := Metric.ball x δ ∩ s
  have hc : Convex ℝ J := (convex_ball x δ).inter hs
  have hd' (t) (ht : t ∈ J) :
      HasDerivWithinAt (fun r => f N r - r • z) (d N t - z) J t := by
    have hi : HasDerivWithinAt (fun r : ℝ => r • z) z J t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).hasDerivWithinAt (s := J)).smul_const z
    exact ((hd N t ht.2).mono inter_subset_right).sub hi
  have hbd (t) (ht : t ∈ J) : ‖d N t - z‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (hPQ hN (hsub ht)).le
  have hm := hc.norm_image_sub_le_of_norm_hasDerivWithin_le hd' hbd
    (show x ∈ J from ⟨Metric.mem_ball_self hδ, hx⟩) hy
  rw [sub_smul, sub_sub_sub_comm]
  exact hm

end GsqgSingular.Galerkin
