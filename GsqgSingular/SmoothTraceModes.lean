/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SmoothTrace
public import GsqgSingular.SmoothTraceCompact

@[expose] public section

/-!
# Convergence of all Fourier modes at a finite endpoint

Uniform kinetic-energy control suffices. In the convolution for mode k,
replace p ∧ (k−p) by p ∧ k. The resulting absolute bound uses one scalar
and one velocity factor. No spatial derivative bound enters this argument.
-/

noncomputable section

open Set Filter
open scoped Topology ENNReal
namespace GsqgSingular.SmoothTrace

variable {α S T M : ℝ} {θ : Path} {u : Velocity} {f : Field}

theorem speed_le {v : Point → Point} (hc : Continuous v) (h : ∀ x, ‖v x‖ ≤ M) :
    speedSqMean v ≤ 2 * M ^ 2 := by
  let e : Field := fun x => (v x).1 ^ 2 + (v x).2 ^ 2
  have hp (x : Point) : 0 ≤ e x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he : speedSqMean v = Decay.envelope 0 e := by
    rw [Decay.envelope]
    simp only [Real.norm_of_nonneg (hp _)]
    rfl
  rw [he]
  refine envelope_bound ((hc.fst.pow 2).add (hc.snd.pow 2)) ?_
  intro x _
  rw [Real.norm_of_nonneg (hp x)]
  have hm : max ‖(v x).1‖ ‖(v x).2‖ ≤ M := h x
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (max_le_iff.mp hm).1 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (max_le_iff.mp hm).2 2
  rw [Real.norm_eq_abs, sq_abs] at h₁ h₂
  exact (add_le_add h₁ h₂).trans_eq (two_mul _).symm

private theorem mode_term_le (α : ℝ) (a : Mode → ℂ) (p k : Mode) :
    ‖rhsTerm α a a p (k-p)‖ ≤ (freq k / 2) *
      (speedWeight α p * ‖a p‖ ^ 2 + ‖a (k-p)‖ ^ 2) := by
  have hw : wedge p (k-p) = wedge p k := by
    simp only [wedge, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
    ring
  have he : (freq p * |symbol α p| * ‖a p‖) ^ 2 =
      speedWeight α p * ‖a p‖ ^ 2 := by
    rw [mul_pow, mul_pow, freq_sq, sq_abs]
    rfl
  simp only [rhsTerm, hw, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ freq p * freq k * |symbol α p| * ‖a p‖ * ‖a (k-p)‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (abs_wedge_le p k) (abs_nonneg _))
          (norm_nonneg _)) (norm_nonneg _)
    _ = freq k / 2 * (2 * (freq p * |symbol α p| * ‖a p‖) * ‖a (k-p)‖) := by ring
    _ ≤ _ := by
      rw [← he]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (freq_nonneg _) (by norm_num))
      linarith only [sq_nonneg (freq p * |symbol α p| * ‖a p‖ - ‖a (k-p)‖)]

/-- A genuine coefficient derivative bound in terms of the two physical
L² means at that time. Only the scalar mean of the square is conserved. -/
theorem mode_bound (h : Solves α f S θ u) {t : ℝ} (ht : t ∈ Icc 0 S) (k : Mode) :
    ‖rhs α (fourier (θ t)) (fourier (θ t)) k‖ ≤
      (freq k / 2) * (speedSqMean (u t) + mean (fun x => f x ^ 2)) := by
  have hv : Continuous (u t) := (EnergyUnique.velocity_slice h ht).continuous
  have hs := Parseval.speed hv (h.law t ht)
  have ha : HasSum (fun p => ‖fourier (θ t) p‖ ^ 2) (mean (fun x => f x ^ 2)) := by
    rw [← h.l2_eq ht]
    exact Parseval.parseval (Lifetime.slice h ht).1.continuous
  have hc : HasSum (fun p => ‖fourier (θ t) (k-p)‖ ^ 2) (mean (fun x => f x ^ 2)) :=
    (Equiv.subLeft k).hasSum_iff.mpr ha
  have hd := (hs.add hc).mul_left (freq k / 2)
  have hb := fun p => mode_term_le α (fourier (θ t)) p k
  exact (hd.summable.of_norm_bounded hb).hasSum.norm_le_of_bounded hd hb

theorem mode_lipschitz
    (hs : ∀ b : ℝ, 0 < b → b < T → Solves α f b θ u)
    (hb : ∀ t ∈ Ico 0 T, speedSqMean (u t) ≤ M) (k : Mode)
    {r s : ℝ} (hr : r ∈ Ico 0 T) (ht : s ∈ Ico 0 T) :
    ‖fourier (θ r) k - fourier (θ s) k‖ ≤
      (freq k / 2) * (M + mean (fun x => f x ^ 2)) * ‖r - s‖ := by
  obtain ⟨b, hbt, hbt'⟩ := exists_between (max_lt hr.2 ht.2)
  have hbr := (max_lt_iff.mp hbt).1
  have hbs := (max_lt_iff.mp hbt).2
  have h := hs b (hr.1.trans_lt hbr) hbt'
  refine (convex_Icc 0 b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t htm => h.coeff_ode htm k) ?_ ⟨ht.1,hbs.le⟩ ⟨hr.1,hbr.le⟩
  intro t htm
  exact (mode_bound h htm k).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hb t ⟨htm.1, htm.2.trans_lt hbt'⟩) le_rfl)
    (div_nonneg (freq_nonneg _) (by norm_num)))

/-- Each scalar Fourier coefficient has a finite terminal limit. -/
theorem scalar_mode_limit (hT : 0 < T)
    (hs : ∀ b : ℝ, 0 < b → b < T → Solves α f b θ u)
    (hb : ∀ t ∈ Ico 0 T, speedSqMean (u t) ≤ M) (k : Mode) :
    ∃ z : ℂ, Tendsto (fun t => fourier (θ t) k) (𝓝[<] T) (𝓝 z) := by
  let L := (𝓝[<] T) ×ˢ (𝓝[<] T)
  let D := (freq k / 2) * (M + mean (fun x => f x ^ 2))
  have h₁ : Tendsto Prod.fst L (𝓝 T) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have h₂ : Tendsto Prod.snd L (𝓝 T) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hz : Tendsto (fun p : ℝ × ℝ => D * ‖p.1-p.2‖) L (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using
      (tendsto_const_nhds (x := D)).mul (h₁.sub h₂).norm
  have hm : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hT
  refine cauchy_map_iff_exists_tendsto.mp (cauchy_map_iff'.mpr
    (tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [tendsto_fst.eventually hm, tendsto_snd.eventually hm] with p hp hq
  rw [dist_eq_norm]
  exact mode_lipschitz hs hb k hp hq

theorem velocity_mode_limits (hT : 0 < T)
    (hs : ∀ b : ℝ, 0 < b → b < T → Solves α f b θ u)
    (hb : ∀ t ∈ Ico 0 T, speedSqMean (u t) ≤ M) (k : Mode) :
    (∃ z : ℂ, Tendsto (fun t => fourier (fun x => (u t x).1) k) (𝓝[<] T) (𝓝 z)) ∧
    (∃ z : ℂ, Tendsto (fun t => fourier (fun x => (u t x).2) k) (𝓝[<] T) (𝓝 z)) := by
  obtain ⟨z, hz⟩ := scalar_mode_limit hT hs hb k
  have hl : ∀ᶠ t in 𝓝[<] T, VelocityLaw α (θ t) (u t) := by
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    obtain ⟨b, htb, hbt⟩ := exists_between ht.2
    exact (hs b (ht.1.trans_lt htb) hbt).law t ⟨ht.1, htb.le⟩
  exact ⟨⟨_, ((tendsto_const_nhds (x := -(k.2:ℂ) * Complex.I * symbol α k)).mul hz).congr'
      (hl.mono fun _ h => (h k).1.symm)⟩,
    ⟨_, ((tendsto_const_nhds (x := (k.1:ℂ) * Complex.I * symbol α k)).mul hz).congr'
      (hl.mono fun _ h => (h k).2.symm)⟩⟩

end GsqgSingular.SmoothTrace
