/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileStatic
public import GsqgSingular.GraphKernelBaseline

@[expose] public section

/-!
# Fixed constants before selection of the first strip

The small period errors hold uniformly in the frequency. Only the
lower bound on the rounded positive integer is needed here.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter GraphLevel FirstScale
open scoped Real Topology ContDiff

variable {e α lo hi κ R : ℝ} {φ : ℝ → ℝ}

theorem density_bounds (h : Band.Bump e φ) :
    ∃ B : ℝ, 0 < B ∧ (∀ y, |signedDensity φ y| ≤ B) ∧
      ∀ y w, |signedDensity φ y - signedDensity φ w| ≤ B * |y-w| := by
  have hp := signedDensity_smooth h
  have hc := GraphKernel.signed_compact h
  obtain ⟨M,_,hM⟩ := Estimates.bounded_support hp.continuous hc
  obtain ⟨L,_,hL⟩ := Estimates.bounded_support
    (contDiff_infty_iff_deriv.mp hp).2.continuous hc.deriv
  refine ⟨max 1 (max M L),lt_of_lt_of_le one_pos (le_max_left _ _),?_,?_⟩
  · exact fun y => (Real.norm_eq_abs _).symm.trans_le
      ((hM y).trans ((le_max_left _ _).trans (le_max_right _ _)))
  intro y w
  have h₁ := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (contDiff_infty_iff_deriv.mp hp).1 x)
    (fun x _ => hL x) (mem_univ w) (mem_univ y)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _))

theorem scale_limit (ha : 1 < α) (hu : α < 2) (hi : ℝ) {p : ℝ → Prop}
    (h : ∀ᶠ δ : ℝ in 𝓝 0, p δ) :
    ∀ᶠ b : ℝ in atTop, ∀ f : ℝ, 0 < f → f ≤ hi →
      let N := waveCount α (Scales.L b 0)
      let δ := f / (N : ℝ)
      0 < N ∧ 0 < δ ∧ δ ≤ 1 ∧ p δ := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp
    (h.and (ge_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)))
  have ht : Tendsto (fun b => Scales.L b 0) atTop atTop := by
    simpa only [Scales.L_zero] using Real.tendsto_exp_atTop
  filter_upwards [ht.eventually_ge_atTop 2,ht.eventually_gt_atTop (hi/ε)] with b h₂ h₃
  intro f hf hf' N δ
  obtain ⟨hN,hδ,_⟩ := first_amplitude_pos (zero_lt_one.trans ha) hu h₂ hf
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hh : δ ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hδ,div_lt_iff₀ hN',mul_comm]
    exact hf'.trans_lt ((div_lt_iff₀ hε).mp (h₃.trans_le
      (waveCount_bounds (zero_lt_one.trans ha) hu h₂).2.1))
  exact ⟨hN,hδ,(hb hh).2,(hb hh).1⟩

theorem period_eq {δ P f : ℝ} {N : ℕ} (hN : 0 < N)
    (hf : f*P = 2*π*N) (hδ : δ = f/(N:ℝ)) : δ*P = 2*π := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [hδ,div_mul_eq_mul_div,hf,mul_div_cancel_right₀ _ hN'.ne']

theorem period_large {δ P : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (hs : δ*P = 2*π) :
    5/2 < P := by
  have hp : 0 < P := pos_of_mul_pos_right (show 0 < δ*P by rw [hs]; positivity) hδ.le
  linarith [Real.pi_gt_three,mul_le_of_le_one_left hp.le hd]

theorem static_scales (ha : 1 < α) (hu : α < 2) (s : Band.Scales (α-1) R e)
    (h : Band.Bump e φ) (hl : 0 < lo) (hh : lo ≤ hi) (hk : 0 < κ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ b : ℝ in atTop, ∀ {P f μ δ : ℝ} {N : ℕ} {u : ℝ → ℂ}
        {I : Set ℝ} {Z : Event → ℝ} (hP : 0 < P),
        N = waveCount α (Scales.L b 0) → δ = f/(N:ℝ) → f*P = 2*π*N → f ∈ Icc lo hi →
        0 < N ∧ 0 < δ ∧ δ ≤ 1 ∧ δ * P = 2*π ∧ 5/2 < P ∧
        (Admissible e I (signedDensity φ) Z →
         SmoothPeriodic (flat hP δ (signedDensity φ)) →
         Band.SmoothWave e φ (α-1) f μ u → (∀ y ∈ Band.I e, κ ≤ (u y).re) →
         baseShear α δ (flat hP δ (signedDensity φ)) ∈ Icc (2*c) (C-c) ∧
         waveShear α δ (leading hP f δ (signedDensity φ) (GraphKernel.firstWave u))
           ∈ Icc (2*c) (C-c)) := by
  obtain ⟨c,C,hc,hC,H⟩ := static_bounds ha hu s h hl hh hk
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [scale_limit ha hu hi H] with b hb
  intro P f μ δ N u I Z hP hN hd hs hf
  subst N δ
  obtain ⟨hN,hδ,hd,H⟩ := hb f (hl.trans_le hf.1) hf.2
  have he := period_eq hN hs rfl
  exact ⟨hN,hδ,hd,he,period_large hδ hd he,H hP hδ he hf hs⟩

end GsqgSingular.FirstProfile
