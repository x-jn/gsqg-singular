/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileBaseSign

@[expose] public section

/-!
# A common pair of static coefficient bounds

All constants are fixed before the period, graph, frequency, and
chosen normalized growing mode. No uniformity in α at either endpoint
is needed.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set MeasureTheory GraphLevel Filter
open GraphKernel (firstWave)
open scoped Real ContDiff Topology

variable {P δ α e R lo hi κ : ℝ} {φ : ℝ → ℝ}

theorem small_power {q C c : ℝ} (hq : 0 < q) (hc : 0 < c) :
    ∀ᶠ δ : ℝ in 𝓝 0, δ^q * C ≤ c := by
  have h : Continuous (fun δ : ℝ => δ^q * C) :=
    (continuous_id.rpow_const (fun _ => Or.inr hq.le)).mul continuous_const
  exact h.continuousAt.eventually (ge_mem_nhds (by simpa [Real.zero_rpow hq.ne'] using hc))

theorem static_bounds (ha : 1 < α) (hu : α < 2) (s : Band.Scales (α-1) R e)
    (h : Band.Bump e φ) (hl : 0 < lo) (hh : lo ≤ hi) (hk : 0 < κ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ δ : ℝ in 𝓝 0, ∀ {P f μ : ℝ} {N : ℕ} {u : ℝ → ℂ}
        {I : Set ℝ} {Z : Event → ℝ} (hP : 0 < P),
        0 < δ → δ*P = 2*π → f ∈ Icc lo hi → f*P = 2*π*N →
        Admissible e I (signedDensity φ) Z →
        SmoothPeriodic (flat hP δ (signedDensity φ)) →
        Band.SmoothWave e φ (α-1) f μ u → (∀ y ∈ Band.I e, κ ≤ (u y).re) →
        baseShear α δ (flat hP δ (signedDensity φ)) ∈ Icc (2*c) (C-c) ∧
        waveShear α δ (leading hP f δ (signedDensity φ) (firstWave u)) ∈ Icc (2*c) (C-c) := by
  let _ : IsProbabilityMeasure (Band.density φ) := h.probability
  let β := Band.beta (Band.density φ) (α-1)
  have hβ : 0 < β := Band.beta_pos s h.profile
  have hw := waveFloor_pos ha hu (hl.le.trans hh) hk
  have he := waveCap_pos ha hu
  let c := min (β/4) (lo^2 * waveFloor α hi κ)
  let C := max (β+β/2) (4*hi^2 * waveCap α) + c
  have hc : 0 < c := by unfold c; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [ge_mem_nhds (show (0:ℝ) < 1 from zero_lt_one),
    small_power (C := Riesz.modeConstant α * 3) (zero_lt_one.trans ha)
      (show 0 < β/4 by positivity),
    small_power (C := Riesz.modeConstant α) (sub_pos.mpr ha)
      (show 0 < min (waveFloor α hi κ/2) 1 by positivity)] with δ hd h₀ h₁
  intro P f μ N u I Z hP hδ hs hf hN A hg H hr
  have hP' : 5/2 < P := by linarith [Real.pi_gt_three,mul_le_of_le_one_left hP.le hd]
  have hb := abs_le.mp (baseShear_error ha hu hP hP' hδ hd hs s h A hg)
  have hw' := waveShear_bounds ha hu hP hP' hδ hd hs hl hf hk A (normalized h s.thin)
    (signedDensity_smooth h) H hr h₁ hN
  have hm : baseError α δ ≤ β/4 := h₀
  have hl₀ : c ≤ β/4 := min_le_left _ _
  have hl₁ : c ≤ lo^2 * waveFloor α hi κ := min_le_right _ _
  have hu₀ : β+β/2 ≤ C-c := by unfold C; rw [add_sub_cancel_right]; exact le_max_left _ _
  have hu₁ : 4*hi^2 * waveCap α ≤ C-c := by unfold C; rw [add_sub_cancel_right]; exact le_max_right _ _
  refine ⟨⟨?_,?_⟩,⟨?_,hw'.2.trans hu₁⟩⟩
  · linarith only [hb.1,hm,hl₀]
  · linarith only [hb.2,hm,hu₀]
  · linarith only [hl₁,hw'.1]

end GsqgSingular.FirstProfile
