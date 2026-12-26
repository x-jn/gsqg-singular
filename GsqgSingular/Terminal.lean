/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TerminalLayer
public import GsqgSingular.Outer

@[expose] public section

/-!
# Terminal criteria on actual closed trajectories

The witnessed times, durations and data may depend on the threshold.
The final extraction uses compactness in H⁴, without identifying any
particular tested point as the singular datum.
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace GsqgSingular.Terminal
open SmoothStability

variable {α S c R : ℝ} {X : Type*} {F : X → Field} {K : Set X}

/-- The observation point can move with the trajectory. -/
def LargeDerivative (α S : ℝ) (F : X → Field) (K : Set X) : Prop :=
  ∀ B : ℝ, ∃ x ∈ K, ∃ L ≤ S, ∃ θ u, Solves α (F x) L θ u ∧
    ∃ t ∈ Icc 0 L, ∃ y, B < ‖fderiv ℝ (u t) y‖

/-- The dimensionless geometric constants c and R are uniform. -/
def LargeDrops (α S c R : ℝ) (F : X → Field) (K : Set X) : Prop :=
  ∀ B : ℝ, ∃ x ∈ K, ∃ L ≤ S, ∃ θ u, Solves α (F x) L θ u ∧
    ∃ t ∈ Icc 0 L, ∃ a > 0, ∃ δ > 0, AreaDrop (θ t) a δ c R ∧ B < a * δ ^ (-α)

theorem large_of_derivative (ha : 1 < α) (hb : α ≤ 2) (h : LargeDerivative α S F K) :
    Outer.Large α S F K := by
  intro B
  obtain ⟨x, hx, L, hL, θ, u, hs, t, ht, y, hbig⟩ := h (2 * B)
  have hu : ContDiff ℝ ∞ (u t) := hs.velocitySmooth.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht, trivial⟩)
  have hbound := fderiv_le_wiener ha hb (Lifetime.slice hs ht) hu.continuous
    (hs.velocityPeriodic t ht) (hs.law t ht) y
  exact ⟨x, hx, L, hL, θ, u, hs, t, ht, by linarith⟩

theorem large_of_fderiv_zero (ha : 1 < α) (hb : α ≤ 2)
    (h : ∀ B : ℝ, ∃ x ∈ K, ∃ L ≤ S, ∃ θ u, Solves α (F x) L θ u ∧
      ∃ t ∈ Icc 0 L, B < ‖fderiv ℝ (u t) 0‖) :
    Outer.Large α S F K := by
  apply large_of_derivative ha hb
  intro B
  obtain ⟨x, hx, L, hL, θ, u, hs, t, ht, hbig⟩ := h B
  exact ⟨x, hx, L, hL, θ, u, hs, t, ht, 0, hbig⟩

theorem large_of_drops (ha : 1 < α) (hb : α < 2) (hc : 0 < c) (hR : 0 < R)
    (h : LargeDrops α S c R F K) : Outer.Large α S F K := by
  intro B
  have hpos := areaConstant_pos ha hb hc hR
  obtain ⟨x, hx, L, hL, θ, u, hs, t, ht, a, ha', δ, hδ, hd, hbig⟩ :=
    h (B / areaConstant α c R)
  rw [div_lt_iff₀ hpos, mul_comm] at hbig
  exact ⟨x, hx, L, hL, θ, u, hs, t, ht, hbig.trans_le
    (hd.le_wiener ha hb (Lifetime.slice hs ht) hc hR hδ ha')⟩

/-- Area drops also force large Jacobians at the origin, with the explicit
factor two from taking the difference of two coordinates. -/
theorem derivative_of_drops (ha : 1 < α) (hb : α < 2) (hc : 0 < c) (hR : 0 < R)
    (h : LargeDrops α S c R F K) : LargeDerivative α S F K := by
  intro B
  have hpos := areaConstant_pos ha hb hc hR
  obtain ⟨x, hx, L, hL, θ, u, hs, t, ht, a, ha', δ, hδ, hd, hbig⟩ :=
    h (2 * B / areaConstant α c R)
  rw [div_lt_iff₀ hpos] at hbig
  have hu : ContDiff ℝ ∞ (u t) := hs.velocitySmooth.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht, trivial⟩)
  have hle := hd.le_fderiv ha hb (Lifetime.slice hs ht) hu.continuous (hs.law t ht) hc hR hδ ha'
  exact ⟨x, hx, L, hL, θ, u, hs, t, ht, 0, by linarith⟩

/-- For fixed geometry the area test loses exactly one factor 2−α. -/
theorem areaConstant_asymptotic (c : ℝ) (hR : 0 < R) :
    Tendsto (fun α : ℝ => areaConstant α c R / (2 - α))
      (𝓝[<] (2 : ℝ)) (𝓝 (c * R ^ (-(4 : ℝ)) / Real.pi)) := by
  have ht : Tendsto (fun α : ℝ => α) (𝓝[<] (2 : ℝ)) (𝓝 2) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he : Tendsto (fun α : ℝ => (-2 : ℝ) - α) (𝓝[<] (2 : ℝ)) (𝓝 (-4)) := by
    rw [show (-4 : ℝ) = -2 - 2 by norm_num]
    exact tendsto_const_nhds.sub ht
  have hp : Tendsto (fun α : ℝ => R ^ (-2 - α)) (𝓝[<] (2 : ℝ)) (𝓝 (R ^ (-(4 : ℝ)))) :=
    tendsto_const_nhds.rpow he (.inl hR.ne')
  refine ((hp.const_mul c).div PV.normal_asymptotic Real.pi_pos.ne').congr (fun α => ?_)
  change c * R ^ (-2 - α) / ((2 - α) * (2 * PV.normal α)) =
    areaConstant α c R / (2 - α)
  rw [areaConstant, mul_comm (2 - α), div_mul_eq_div_div]

section Stationary

open scoped Real

theorem cosine_drop {s : ℝ} (hl : π / 3 ≤ ‖s‖) (hu : ‖s‖ ≤ 5 * (π / 3)) :
    1 / 2 ≤ 1 - Real.cos s := by
  rw [Real.norm_eq_abs] at hl hu
  have h : Real.cos |s| ≤ Real.cos (π / 3) := by
    by_cases hπ : |s| ≤ π
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hπ hl
    rw [← Real.cos_two_pi_sub |s|]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  rw [Real.cos_abs, Real.cos_pi_div_three] at h
  linarith

theorem wave_drop (p : Mode) (hp : 0 < ‖Constant.angle p‖) :
    AreaDrop (Constant.wave p) 1 ((π / 3) / ‖Constant.angle p‖) 4 6 := by
  refine areaDrop_of_profile (P := Constant.angle p) (D := Constant.angle p)
    (by positivity) (div_mul_cancel₀ (π / 3) hp.ne') ?_ ?_ ?_
  · intro x _
    rw [sub_self, norm_zero]
    positivity
  · intro x
    simpa only [Constant.wave, map_zero, Real.cos_zero] using Real.cos_le_one (Constant.angle p x)
  intro x _ hl hu
  simpa only [Constant.wave, map_zero, Real.cos_zero] using cosine_drop hl hu

/-- The geometric test is nonempty even on stationary orbits. Without
compactness, arbitrarily large observed values can have infinite lifetimes. -/
theorem stationary_drops (ha : 1 < α) (hS : 0 < S) :
    LargeDrops α S 4 6 Constant.wave univ ∧
      ∀ p : Mode, lifetime α (Constant.wave p) = ⊤ := by
  refine ⟨?_, Constant.lifetime_wave α⟩
  intro B
  obtain ⟨n,hn⟩ := exists_nat_gt (max B 1 * (π / 3))
  let p : Mode := (n,0)
  have hn' : (n : ℝ) ≤ ‖Constant.angle p‖ := by
    have h := (Constant.angle p).le_opNorm (1,0)
    have hv : ‖((1,0) : Point)‖ = 1 := by simp [Prod.norm_def]
    rw [hv, mul_one] at h
    simpa [p, Constant.angle_apply, Real.norm_eq_abs] using h
  have hpos : 0 < ‖Constant.angle p‖ := lt_of_lt_of_le (by
    have h : 0 < max B 1 * (π / 3) := by positivity
    exact h.trans hn) hn'
  have hbig := (lt_div_iff₀ (show 0 < π / 3 by positivity)).mpr (hn.trans_le hn')
  have h₁ := (le_max_right B 1).trans hbig.le
  have h₂ := Real.rpow_le_rpow_of_exponent_le h₁ ha.le
  rw [Real.rpow_one] at h₂
  refine ⟨p, trivial, S, le_rfl, _, _, Constant.solves_wave α S p hS, 0,
    left_mem_Icc.mpr hS.le, 1, one_pos, _, by positivity, wave_drop p hpos, ?_⟩
  rw [one_mul, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  exact ((le_max_left _ _).trans_lt hbig).trans_le h₂

end Stationary

variable [TopologicalSpace X]

theorem compact_derivative (ha : 1 < α) (hb : α ≤ 2) (hS : 0 < S)
    (hk : IsCompact K) (hf : ∀ x ∈ K, SmoothPeriodic (F x))
    (hc : ∀ x ∈ K, Tendsto (fun y => sqDist 4 (F x) (F y)) (𝓝[K] x) (𝓝 0))
    (hd : LargeDerivative α S F K) :
    ∃ x ∈ K, ∃ T ≤ S, BlowupAt α T (center (F x)) :=
  Outer.compact_failure ha hb hS hk hf hc (large_of_derivative ha hb hd)

theorem compact_drops (ha : 1 < α) (hb : α < 2) (hS : 0 < S)
    (hc : 0 < c) (hR : 0 < R)
    (hk : IsCompact K) (hf : ∀ x ∈ K, SmoothPeriodic (F x))
    (hcont : ∀ x ∈ K, Tendsto (fun y => sqDist 4 (F x) (F y)) (𝓝[K] x) (𝓝 0))
    (hd : LargeDrops α S c R F K) :
    ∃ x ∈ K, ∃ T ≤ S, BlowupAt α T (center (F x)) :=
  Outer.compact_failure ha hb.le hS hk hf hcont (large_of_drops ha hb hc hR hd)

/-- Equality is attained in the signed Fourier observable on a single
cosine mode. These stationary examples have infinite smooth lifespan. -/
theorem Z_wave (ha : 1 < α) (hb : α ≤ 2) (p : Mode) :
    Z α (Constant.wave p) = freq p ^ α := by
  have hf : SmoothPeriodic (Constant.wave p) :=
    ⟨Constant.smooth_wave p, Constant.periodic_wave p⟩
  have h (k : Mode) : spectral α (Constant.wave p) k =
      (freq p ^ α : ℝ) * fourier (Constant.wave p) k := by
    by_cases h₁ : k = p
    · rw [h₁, spectral]
    by_cases h₂ : k = -p
    · rw [h₂, spectral, freq_neg]
    simp [spectral, Constant.fourier_wave, h₁, h₂]
  have hsum := Z_hasSum ha hb hf
  have h₀ : HasSum (fourier (Constant.wave p)) (1 : ℂ) := by
    simpa [Synthesis.basis, Synthesis.character, Constant.wave] using PV.inversion_hasSum hf 0
  apply Complex.ofReal_injective
  have he : spectral α (Constant.wave p) = fun k =>
      ((freq p ^ α : ℝ) : ℂ) * fourier (Constant.wave p) k := funext h
  rw [he] at hsum
  exact hsum.unique (by simpa only [mul_one] using
    (h₀.mul_left ((freq p ^ α : ℝ) : ℂ)))

end GsqgSingular.Terminal
