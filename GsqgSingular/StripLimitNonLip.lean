/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitInverse
public import GsqgSingular.StripLimitLipEstimate
public import GsqgSingular.StripLimitEndpoint
public import GsqgSingular.StripLimitCritical

@[expose] public section

/-!
# Failure of local Lipschitz continuity of the terminal velocity

The inverse constitutive law transfers a local Lipschitz estimate for
the velocity to a critical modulus for the scalar gradient. This argument
uses the global sub-Lipschitz estimates only away from the origin and to
justify passage to the terminal integral.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace GsqgSingular.StripLimit
open SmoothStability Inverse

variable {α T M : ℝ} {f z : Field} {ψ : Path} {v : Velocity} {A : ℝ → ℝ}

theorem inverse_terminal (ha : 1 < α) (hu : α < 2) (hT : 0 < T)
    (hs : ∀ b : ℝ, 0 < b → b < T → Solves α f b ψ v)
    (hv : VelocityTrace T v (Ioo 0 1) M A)
    (hD : TendstoUniformly (fun t => fderiv ℝ (ψ t)) (fderiv ℝ z) (𝓝[<] T))
    (b : Bool) (x : Point) :
    (∫ y, Terminal.density (2 - α) (fun w => rotated b (v T w)) x y) =
      PV.normal (2 - α) * fderiv ℝ z x (Spatial.dir b) := by
  let γ := ((2 - α) + 1) / 2
  have hγ : γ ∈ Ioo (0:ℝ) 1 := by unfold γ; constructor <;> linarith
  have hg : 2 - α < γ := by unfold γ; linarith
  have ht : ∀ᶠ t in 𝓝[<] T, t ∈ Icc 0 T :=
    mem_of_superset (Ico_mem_nhdsLT hT) Ico_subset_Icc_self
  have hr := regular_near_end hT hs
  have H := integral_limit (v := fun t y => rotated b (v t y))
    (p := fun y => rotated b (v T y)) (A := A γ) (M := M)
    (sub_pos.mpr hu) hg hγ.2.le
    (hr.mono fun _ h => (rotated_continuous b).comp h.2.1.continuous)
    (ht.mono fun t h y => (rotated_norm b _).trans (hv.2.2.2.2.1 t h y))
    (ht.mono fun t h y w => (rotated_dist b _ _).trans (hv.2.2.2.2.2.1 γ hγ t h y w))
    (fun y => (rotated_continuous b).continuousAt.tendsto.comp
      (hv.2.2.2.2.2.2.1.tendsto_at y)) x
  have ev : Continuous (fun L : Point →L[ℝ] ℝ => L (Spatial.dir b)) :=
    continuous_id.clm_apply continuous_const
  refine tendsto_nhds_unique H (((ev.continuousAt.tendsto.comp (hD.tendsto_at x)).const_mul
    (PV.normal (2 - α))).congr' ?_)
  exact hr.mono fun _ h => (inverse_smooth ha hu h.1 h.2.1 h.2.2.1 h.2.2.2 b x).symm

private theorem terminal_integrable (ha : 1 < α) (hu : α < 2) (hT : 0 < T)
    (hv : VelocityTrace T v (Ioo 0 1) M A) (b : Bool) (x : Point) :
    Integrable (Terminal.density (2 - α) (fun y => rotated b (v T y)) x) := by
  let γ := ((2 - α) + 1) / 2
  have hγ : γ ∈ Ioo (0:ℝ) 1 := by unfold γ; constructor <;> linarith
  have hg : 2 - α < γ := by unfold γ; linarith
  have ht := right_mem_Icc.mpr hT.le
  exact Inverse.density_integrable (M := M) (A := A γ) (sub_pos.mpr hu) hg hγ.2.le
    ((rotated_continuous b).comp (hv.face_continuous hT))
    (fun y => (rotated_norm b _).trans (hv.2.2.2.2.1 T ht y))
    (fun y w => (rotated_dist b _ _).trans (hv.2.2.2.2.2.1 γ hγ T ht y w)) x

theorem critical_of_local_lipschitz (ha : 1 < α) (hu : α < 2) (hT : 0 < T)
    (hs : ∀ b : ℝ, 0 < b → b < T → Solves α f b ψ v)
    (hv : VelocityTrace T v (Ioo 0 1) M A)
    (hD : TendstoUniformly (fun t => fderiv ℝ (ψ t)) (fderiv ℝ z) (𝓝[<] T))
    {W : Set Point} (hW : W ∈ 𝓝 (0 : Point))
    {L : ℝ≥0} (hL : LipschitzOnWith L (v T) W) : CriticalAtZero α z := by
  obtain ⟨r, hr, hw⟩ := Metric.mem_nhds_iff.mp hW
  let R := r/3
  have hR : 0 < R := by unfold R; positivity
  have hsub (x : Point) (hx : ‖x‖ ≤ 2*R) : x ∈ W := by
    apply hw
    rw [Metric.mem_ball, dist_zero_right]
    unfold R at hx
    linarith
  let β := 2 - α
  have hb : 0 < β := sub_pos.mpr hu
  have hβ : β < 1 := by unfold β; linarith
  have hγ : 1 - β ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith
  have hn := normal_positive hb hβ
  let C := lipConstant β L (A (1-β)) R / PV.normal β
  let K := |C| + 1
  have hK : 0 < K := by unfold K; positivity
  have hCK : C ≤ K := (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨2 * K, by positivity, R, hR, ?_⟩
  intro x hx
  by_cases hx₀ : x = 0
  · rw [hx₀, sub_self, norm_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
  have h₀ := norm_pos_iff.mpr hx₀
  have hdir (b : Bool) :
      ‖fderiv ℝ z x (Spatial.dir b) - fderiv ℝ z 0 (Spatial.dir b)‖ ≤
        K * ‖x‖ ^ (α-1) := by
    have h := lip_estimate (p := fun y => rotated b (v T y))
      (B := A (1 - β)) hb hβ L.coe_nonneg
      (fun y w hy hw' => (rotated_dist b _ _).trans
        (hL.dist_le_mul y (hsub y hy) w (hsub w hw')))
      (fun y w => (rotated_dist b _ _).trans
        (hv.2.2.2.2.2.1 (1-β) hγ T (right_mem_Icc.mpr hT.le) y w))
      (terminal_integrable ha hu hT hv b) h₀ hx.le
    unfold β at h
    rw [inverse_terminal ha hu hT hs hv hD b x, inverse_terminal ha hu hT hs hv hD b 0,
      ← mul_sub, abs_mul, abs_of_pos hn, show 1 - (2-α) = α-1 by ring] at h
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hCK (Real.rpow_nonneg (norm_nonneg _) _))
    unfold C
    rw [div_mul_eq_mul_div, le_div_iff₀' hn, show 1 - β = α - 1 by unfold β; ring]
    exact h
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  rw [EnergyUnique.gradient_components]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact (add_le_add (mul_le_mul (norm_fst_le y) (hdir false) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le y) (hdir true) (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

theorem terminal_not_lipschitz (ha : 1 < α) (hu : α < 2) (hT : 0 < T)
    (hs : ∀ b : ℝ, 0 < b → b < T → Solves α f b ψ v)
    (hv : VelocityTrace T v (Ioo 0 1) M A)
    (hD : TendstoUniformly (fun t => fderiv ℝ (ψ t)) (fderiv ℝ z) (𝓝[<] T))
    (hn : ¬ CriticalAtZero α z) {W : Set Point} (hW : W ∈ 𝓝 (0 : Point)) (L : ℝ≥0) :
    ¬ LipschitzOnWith L (v T) W :=
  fun h => hn (critical_of_local_lipschitz ha hu hT hs hv hD hW h)

end GsqgSingular.StripLimit
