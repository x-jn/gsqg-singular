/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldPeriod
public import GsqgSingular.OldFieldHarmonic
public import GsqgSingular.OldFieldShearSign
public import GsqgSingular.FirstProfileWaveSign

@[expose] public section

/-!
# The exact lower-left coefficient in the plane

For the harmonic frequency f, take an integer number of waves in
each expanding periodic cell. Equality in the central quarter of the
cell and the uniform tail estimate transfer the two periodic bounds
without any loss of the lower constant.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology Real
namespace GsqgSingular.OldField
open GraphLevel FirstProfile Stretch
open GraphKernel (firstWave)

variable {α f lo hi κ e μ ε η : ℝ} {p φ : ℝ → ℝ} {u : ℝ → ℂ}
  {I : Set ℝ} {Z : Event → ℝ}

theorem large_cell (ha : 1 < α) (hf : 0 < f) (hε : 0 < ε) (hη : 0 < η) (C D : ℝ) :
    ∃ (N : ℕ) (P δ : ℝ), 4 ≤ P ∧ 0 < δ ∧ δ ≤ 1 ∧ δ*P = 2*π ∧
      f*P = 2*π*N ∧ C*(P/4)^(1-α) ≤ ε ∧ δ^(α-1)*D ≤ η := by
  let P := fun n : ℕ => (2*π/f)*(n:ℝ)
  let δ := fun n : ℕ => 2*π/P n
  have hP : Tendsto P atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_const_nhds.div_atTop hP
  have hA : Tendsto (fun n => C*(P n/4)^(1-α)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp
      (hP.atTop_div_const (by norm_num : (0:ℝ) < 4))).const_mul C
    simpa only [Function.comp_def,neg_sub,mul_zero] using h
  have hB : Tendsto (fun n => δ n^(α-1)*D) atTop (𝓝 0) := by
    have h := (hδ.rpow_const (Or.inr (sub_pos.mpr ha).le)).mul_const D
    simpa only [Real.zero_rpow (sub_pos.mpr ha).ne',zero_mul] using h
  obtain ⟨N,hN,h₁,h₂,h₃⟩ := ((hP.eventually_ge_atTop 4).and
    ((hδ.eventually (gt_mem_nhds zero_lt_one)).and
      ((hA.eventually (gt_mem_nhds hε)).and (hB.eventually (gt_mem_nhds hη))))).exists
  have hpos : 0 < P N := by linarith
  refine ⟨N,P N,δ N,hN,div_pos (by positivity) hpos,h₁.le,div_mul_cancel₀ _ hpos.ne',?_,
    h₂.le,h₃.le⟩
  unfold P
  field_simp

theorem plane_wave_bounds (ha : 1 < α) (hu : α < 2) (hl : 0 < lo)
    (hf : f ∈ Icc lo hi) (hk : 0 < κ) (A : Admissible e I p Z)
    (hn : Normalized e p) (hp : ContDiff ℝ ∞ p)
    (h : Band.SmoothWave e φ (α-1) f μ u) (hr : ∀ y ∈ Band.I e, κ ≤ (u y).re)
    {B : ℝ} (hb : ∀ y, |p y| ≤ B) :
    β₁ α (harmonic f p u) ∈ Icc (2*lo^2 * waveFloor α hi κ) (4*hi^2 * waveCap α) := by
  have hf₀ := hl.trans_le hf.1
  have hw := eigen_harmonic A h hb
  obtain ⟨C,_,hC⟩ := central_error ha hu hw.nonneg
  have hpos := waveFloor_pos ha hu (hf₀.le.trans hf.2) hk
  have hη : 0 < min (waveFloor α hi κ/2) 1 := lt_min (by positivity) zero_lt_one
  have hs (ε : ℝ) (hε : 0 < ε) :
      2*lo^2 * waveFloor α hi κ ≤ β₁ α (harmonic f p u) + ε ∧
      β₁ α (harmonic f p u) ≤ 4*hi^2 * waveCap α + ε := by
    obtain ⟨N,P,δ,hP,hδ,hd,hs,hN,h₁,h₂⟩ := large_cell ha hf₀ hε hη C (Riesz.modeConstant α)
    have hp₀ : 0 < P := by linarith
    have hp₁ : 5/2 < P := by linarith
    have hh := leading_regular hp₀ hp₁ hδ hs A hp h.smooth hN
    have he := hC hP hδ hh (leading_bound hp₀ δ hw.toUniform) hw.toUniform
      (eigen_flat A f u) (leading_match hp₀ hδ f p u)
    have hlr := waveShear_bounds ha hu hp₀ hp₁ hδ hd hs hl hf hk A hn hp h hr h₂ hN
    have hu' : |waveShear α δ (leading hp₀ f δ p (firstWave u)) -
        β₁ α (harmonic f p u)| ≤ ε := (EarlyStretch.box_of_norm (he.trans h₁)).c
    obtain ⟨hh₁,hh₂⟩ := abs_le.mp hu'
    constructor <;> linarith only [hh₁,hh₂,hlr.1,hlr.2]
  exact ⟨le_of_forall_pos_le_add (fun ε hε => (hs ε hε).1),
    le_of_forall_pos_le_add (fun ε hε => (hs ε hε).2)⟩

theorem eigen_shear (ha : 1 < α) (hu : α < 2) (hl : 0 < lo)
    (hf : f ∈ Icc lo hi) (hk : 0 < κ) (he : 0 < e) (he' : e ≤ 1/10)
    (hp : Band.Bump e φ) (h : Band.SmoothWave e φ (α-1) f μ u)
    (hr : ∀ y ∈ Band.I e, κ ≤ (u y).re) :
    0 < β₀ α (strip φ) ∧
    0 < 2*lo^2 * waveFloor α hi κ ∧
    β₁ α (harmonic f (signedDensity φ) u) ∈
      Icc (2*lo^2 * waveFloor α hi κ) (4*hi^2 * waveCap α) := by
  obtain ⟨B,_,hb⟩ := density_bounds hp he'
  have A : Admissible e univ (signedDensity φ) 0 :=
    admissible_of_bump hp he he' contDiffOn_const (by intro w _; norm_num [Pi.zero_def])
  have hpos := waveFloor_pos ha hu (hl.le.trans (hf.1.trans hf.2)) hk
  exact ⟨shear_positive ha hu hp he' he,by positivity,
    plane_wave_bounds ha hu hl hf hk A (normalized hp he') (signedDensity_smooth hp) h hr hb⟩

end GsqgSingular.OldField
end
