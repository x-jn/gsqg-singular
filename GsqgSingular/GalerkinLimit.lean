/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GalerkinCompact
public import GsqgSingular.ModeDeriv

@[expose] public section

/-!
# Passing to the singular gSQG equation in angular variables

The two factors of the nonlinear term consume one spatial weight apiece.
Four additional powers on one factor give a summable majorant over the
entire lattice, independent of the observation time, output mode and cutoff.
Joint convergence of the two input coefficients therefore suffices for
joint convergence of the derivatives, with the projection eventually
absent at each fixed output mode.
-/

noncomputable section

open Filter Set Topology

namespace GsqgSingular.Galerkin

variable {α S : ℝ} {a₀ : Coeff} {a : ℕ → Orbit} {b : Orbit}

/-- One summable bound for the convolution, with all truncations included. -/
theorem truncation_majorant (hu : α ≤ 2) (ht : ∀ N, Truncated α S N a₀ (a N))
    (hb : Bounds S a) :
    ∃ B : Mode → ℝ, Summable B ∧ ∀ N, ∀ t ∈ Icc 0 S, ∀ k p : Mode,
      ‖rhsTerm α (a N t) (a N t) p (k - p)‖ ≤ B p := by
  obtain ⟨C, hc, hC⟩ := uniform_rapid ht hb 5
  obtain ⟨D, _, hD⟩ := uniform_rapid ht hb 1
  refine ⟨_, (Decay.summable_plane.mul_left C).mul_right D, fun N t h k p => ?_⟩
  have hp : Decay.weight p * ‖a N t p‖ ≤ C * (1 / Decay.weight p ^ 4) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos (Decay.weight_pos p) _)]
    calc
      _ = Decay.weight p ^ 5 * ‖a N t p‖ := by ring
      _ ≤ C := hC N t h p
  have hq := hD N t h (k - p)
  have hterm := rhsTerm_bound hu 0 (a N t) (a N t) p (k - p)
  simp only [pow_zero, one_mul, zero_add, pow_one] at hq hterm
  exact hterm.trans (mul_le_mul hp hq
    (mul_nonneg (Decay.weight_pos _).le (norm_nonneg _)) (by positivity))

/-- Uniform Lipschitz control in time does not require differentiating
the truncation in the index. -/
theorem truncation_deriv_bound (hu : α ≤ 2) (ht : ∀ N, Truncated α S N a₀ (a N))
    (hb : Bounds S a) :
    ∃ C : ℝ, ∀ N, ∀ t ∈ Icc 0 S, ∀ k : Mode,
      ‖project N (rhs α (a N t) (a N t)) k‖ ≤ C := by
  obtain ⟨B, hB, h⟩ := truncation_majorant hu ht hb
  refine ⟨∑' p, B p, fun N t ht' k => ?_⟩
  have hs := hB.of_nonneg_of_le (fun _ => norm_nonneg _) (h N t ht' k)
  have hbound := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (h N t ht' k) hB)
  unfold project
  split
  · exact hbound
  · rw [norm_zero]
    exact (norm_nonneg _).trans hbound

/-- Joint convergence for the orbit at each frequency on both time faces. -/
theorem joint_truncation_limit (hu : α ≤ 2) (ht : ∀ N, Truncated α S N a₀ (a N))
    (hb : Bounds S a) {U : Filter ℕ}
    (hp : ∀ t ∈ Icc 0 S, ∀ k, Tendsto (fun N => a N t k) U (𝓝 (b t k)))
    {t : ℝ} (h : t ∈ Icc 0 S) (k : Mode) :
    Tendsto (fun z : ℕ × ℝ => a z.1 z.2 k) (U ×ˢ 𝓝[Icc 0 S] t) (𝓝 (b t k)) := by
  obtain ⟨C, hC⟩ := truncation_deriv_bound hu ht hb
  exact joint_limit_of_deriv_bound (f := fun N t => a N t k)
    (d := fun N t => project N (rhs α (a N t) (a N t)) k)
    (convex_Icc ..) h (fun N y hy => (ht N).deriv y hy k)
    (fun N y hy => hC N y hy k) (hp t h k)

/-- Tannery's theorem on a product filter, including removal of the outer cutoff. -/
theorem joint_rhs_limit (hu : α ≤ 2) (ht : ∀ N, Truncated α S N a₀ (a N))
    (hb : Bounds S a) {U : Filter ℕ} (hU : U ≤ atTop)
    (hp : ∀ t ∈ Icc 0 S, ∀ k, Tendsto (fun N => a N t k) U (𝓝 (b t k)))
    {t : ℝ} (h : t ∈ Icc 0 S) (k : Mode) :
    Tendsto (fun z : ℕ × ℝ => project z.1 (rhs α (a z.1 z.2) (a z.1 z.2)) k)
      (U ×ˢ 𝓝[Icc 0 S] t) (𝓝 (rhs α (b t) (b t) k)) := by
  let L := U ×ˢ 𝓝[Icc 0 S] t
  obtain ⟨B, hB, hmajor⟩ := truncation_majorant hu ht hb
  have ht' : ∀ᶠ z : ℕ × ℝ in L, z.2 ∈ Icc 0 S :=
    tendsto_snd.eventually (show ∀ᶠ y in 𝓝[Icc 0 S] t, y ∈ Icc 0 S from self_mem_nhdsWithin)
  have hall : Tendsto (fun z : ℕ × ℝ => rhs α (a z.1 z.2) (a z.1 z.2) k)
      L (𝓝 (rhs α (b t) (b t) k)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun (z : ℕ × ℝ) p => rhsTerm α (a z.1 z.2) (a z.1 z.2) p (k - p))
      (g := fun p => rhsTerm α (b t) (b t) p (k - p)) hB (fun p => ?_) ?_
    · exact (tendsto_const_nhds.mul (joint_truncation_limit hu ht hb hp h p)).mul
        (joint_truncation_limit hu ht hb hp h (k - p))
    · exact ht'.mono fun z hz => hmajor z.1 z.2 hz k
  apply hall.congr'
  have hk : ∀ᶠ z : ℕ × ℝ in L, k ∈ box z.1 :=
    tendsto_fst.eventually ((eventually_in_box k).filter_mono hU)
  filter_upwards [hk] with z hz
  simp only [project, ite_eq_left hz]

/-- Every pointwise cluster point along a filter finer than the Fréchet
filter satisfies the full coefficient system with the prescribed data. -/
theorem limit_properties (hu : α ≤ 2) (hS : 0 < S)
    (ht : ∀ N, Truncated α S N a₀ (a N)) (hb : Bounds S a)
    {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop)
    (hp : ∀ t ∈ Icc 0 S, ∀ k, Tendsto (fun N => a N t k) U (𝓝 (b t k))) :
    b 0 = a₀ ∧ (∀ t ∈ Icc 0 S, Synthesis.Symmetric (b t)) ∧ Rapid S b ∧ ODE α S b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext k
    refine tendsto_nhds_unique (hp 0 (left_mem_Icc.mpr hS.le) k) ?_
    apply (tendsto_const_nhds (x := a₀ k)).congr'
    filter_upwards [(eventually_in_box k).filter_mono hU] with N hN
    simp only [(ht N).initial, project, ite_eq_left hN]
  · intro t h k
    refine tendsto_nhds_unique (hp t h k).star ?_
    exact (hp t h (-k)).congr (fun N => ((ht N).symm t h k).symm)
  · intro m
    obtain ⟨C, _, hC⟩ := uniform_rapid ht hb m
    refine ⟨C, fun t h k => ?_⟩
    exact le_of_tendsto (tendsto_const_nhds.mul (hp t h k).norm)
      (Eventually.of_forall fun N => hC N t h k)
  · intro t h k
    exact deriv_of_joint_limit (f := fun N t => a N t k)
      (d := fun N t => project N (rhs α (a N t) (a N t)) k)
      (convex_Icc ..) h (fun N y hy => (ht N).deriv y hy k)
      (fun y hy => hp y hy k) (joint_rhs_limit hu ht hb hU hp h k)

/-- Uniform Sobolev estimates of all orders yield a single rapidly decreasing
solution of the infinite Fourier system on the same closed time interval. -/
theorem limit_exists (hu : α ≤ 2) (hS : 0 < S)
    (ht : ∀ N, Truncated α S N a₀ (a N)) (hb : Bounds S a) :
    ∃ b : Orbit, b 0 = a₀ ∧ (∀ t ∈ Icc 0 S, Synthesis.Symmetric (b t)) ∧
      Rapid S b ∧ ODE α S b := by
  obtain ⟨b, hp⟩ := pointwise_limit ht hb (Ultrafilter.of atTop)
  exact ⟨b, limit_properties hu hS ht hb (Ultrafilter.of_le atTop) hp⟩

end GsqgSingular.Galerkin
