/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitNonLip

@[expose] public section

/-!
# Local divergence along the actual maximal trajectory

For each radius and threshold, the limiting trace supplies a fixed pair
of points witnessing failure of the modulus. The same pair violates the
bound at every sufficiently late time. The mean value inequality on a
convex ball then gives points with large derivatives.
-/

noncomputable section
open Set Filter
open scoped Topology NNReal ContDiff
namespace GsqgSingular.StripLimit

variable {α T M : ℝ} {f z : Field} {ψ : Path} {v : Velocity} {A : ℝ → ℝ}

/-- All three violations occur on every sufficiently late slice.
The points witnessing the three bounds may differ. -/
def DivergesAtZero (α T : ℝ) (ψ : Path) (v : Velocity) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ K : ℝ, 0 < K → ∀ᶠ t in 𝓝[<] T,
    (∃ x : Point, ‖x‖ < r ∧ K * ‖x‖ ^ (α - 1) <
      ‖fderiv ℝ (ψ t) x - fderiv ℝ (ψ t) 0‖) ∧
    (∃ x : Point, ‖x‖ < r ∧ K < ‖fderiv ℝ (fderiv ℝ (ψ t)) x‖) ∧
    (∃ x : Point, ‖x‖ < r ∧ K < ‖fderiv ℝ (v t) x‖)

private theorem large_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Point → E} {r K : ℝ} {x y : Point} (hd : Differentiable ℝ p)
    (hx : ‖x‖ < r) (hy : ‖y‖ < r) (hl : K * dist x y < dist (p x) (p y)) :
    ∃ w : Point, ‖w‖ < r ∧ K < ‖fderiv ℝ p w‖ := by
  by_contra! h
  rw [dist_eq_norm, dist_eq_norm] at hl
  exact hl.not_ge ((convex_ball (0 : Point) r).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => hd w) (fun w hw => h w (by simpa [Metric.mem_ball] using hw))
    (by simpa [Metric.mem_ball] using hy) (by simpa [Metric.mem_ball] using hx))

theorem local_divergence (ha : 1 < α) (hu : α < 2) (hT : 0 < T)
    (hs : ∀ b : ℝ, 0 < b → b < T → Solves α f b ψ v)
    (hv : VelocityTrace T v (Ioo 0 1) M A)
    (hD : TendstoUniformly (fun t => fderiv ℝ (ψ t)) (fderiv ℝ z) (𝓝[<] T))
    (hn : ¬ CriticalAtZero α z) : DivergesAtZero α T ψ v := by
  intro r hr K hK
  obtain ⟨x, hx, hbad⟩ : ∃ x : Point, ‖x‖ < min r 1 ∧
      K * ‖x‖ ^ (α - 1) < ‖fderiv ℝ z x - fderiv ℝ z 0‖ := by
    by_contra! h
    exact hn ⟨K, hK, min r 1, lt_min hr one_pos, h⟩
  have hfail := terminal_not_lipschitz ha hu hT hs hv hD hn
    (Metric.ball_mem_nhds (0 : Point) hr) ⟨K,hK.le⟩
  obtain ⟨y, hy, w, hw, hvbad⟩ :
      ∃ y ∈ Metric.ball (0:Point) r, ∃ w ∈ Metric.ball (0:Point) r,
        K * dist y w < dist (v T y) (v T w) := by
    by_contra! h
    exact hfail (LipschitzOnWith.of_dist_le_mul (fun y hy w hw => h y hy w hw))
  have ht := ((hD.tendsto_at x).sub (hD.tendsto_at 0)).norm
  have hvlim := hv.2.2.2.2.2.2.1
  have ht' := (hvlim.tendsto_at y).dist (hvlim.tendsto_at w)
  filter_upwards [ht.eventually (lt_mem_nhds hbad), ht'.eventually (lt_mem_nhds hvbad),
    regular_near_end hT hs] with t hd hd' h
  obtain ⟨hx', h₁⟩ := lt_min_iff.mp hx
  refine ⟨⟨x, hx', hd⟩, ?_, large_deriv (h.2.1.differentiable (by simp))
    (by simpa [Metric.mem_ball] using hy : ‖y‖ < r)
    (by simpa [Metric.mem_ball] using hw : ‖w‖ < r) hd'⟩
  refine large_deriv ((h.1.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp))
    hx' (by simpa using hr : ‖(0:Point)‖ < r) ?_
  have hs' : ‖x‖ ≤ ‖x‖ ^ (α - 1) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
      (norm_nonneg x) h₁.le (sub_nonneg.mpr ha.le) (show α-1 ≤ 1 by linarith)
  rw [dist_zero_right, dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left hs' hK.le).trans_lt hd

end GsqgSingular.StripLimit
