module

public import GsqgSingular.HyperplaneRows
public import GsqgSingular.BandWave

@[expose] public section

/-!
# The frozen inverse in `ev:short` at the selected scale

In the principal strip the window length is paid twice. Off the strip
one factor is replaced by the inverse square root of the spectral gap.
The chosen mode has zero shear, regardless of the shear in the true flow.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set
open scoped RealInnerProductSpace
open Band (Scales Profile)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε k μ L l a t : ℝ}

/-- The three weights `𝔠(k)`, with the half-power expressed by a square root. -/
def cost (L μ k : ℝ) :=
  if |k| ≤ 7 / 2 then
    if abs (|k| - 1) ≤ μ then (L / μ) ^ 2 else L / μ / Real.sqrt μ
  else L / μ

theorem cost_pos (hL : 0 < L) (hμ : 0 < μ) (k : ℝ) : 0 < cost L μ k := by
  unfold cost
  split_ifs <;> positivity

def gapScale (ν : Measure ℝ) [IsProbabilityMeasure ν] (q R : ℝ) :=
  min 1 (min (3 / 8 * Band.kc ν q 0) (R - Band.kc ν q 0))

def timeScale (ν : Measure ℝ) [IsProbabilityMeasure ν] (q : ℝ) :=
  max (7 / 2) (2 / (3 / 4 * Band.kc ν q 0))

theorem gapScale_pos (s : Scales q R ε) (p : Profile ε ν) : 0 < gapScale ν q R := by
  have := Band.kc_pos s p le_rfl (Band.Bstar_pos s p)
  exact lt_min zero_lt_one (lt_min (by positivity) (sub_pos.mpr (Band.kc_lt s p le_rfl)))

theorem timeScale_ge (ν : Measure ℝ) [IsProbabilityMeasure ν] (q : ℝ) : 7 / 2 ≤ timeScale ν q :=
  le_max_left _ _

/-- Quantitative properties of the two scalars `μ` and `λ_f` needed for
the frequency split. The selected wave satisfies all of them. -/
structure Tuned (ν : Measure ℝ) [IsProbabilityMeasure ν] (q R μ l : ℝ) : Prop where
  small : μ ∈ Ioc (0:ℝ) 1
  lower : 3 / 4 * Band.kc ν q 0 ≤ l
  upper : l ≤ Band.kc ν q 0
  gap : Band.kc ν q 0 - l ≤ gapScale ν q R * μ

/-- The tuning properties hold for the actual wave frequency selected
by the variational pencil. Its rate is exactly the weight exponent. -/
theorem tuned_wave (s : Scales q R ε) (p : Profile ε ν) :
    ∃ μ₀ > 0, ∀ μ ∈ Ioo (0:ℝ) μ₀, ∃ l, Tuned ν q R μ l ∧
      Band.tauSq ν q l 0 = μ ^ 2 ∧ Band.sigma ν q l 0 = l * μ ∧
      ∃ x y : Band.Space ν, ⟪Band.e ν,x⟫ = 1 ∧ Band.Mode ν q l 0 μ x y := by
  obtain ⟨μ₀,c,_,hμ₀,hc,_,hw⟩ := Band.selected_wave s p
  have hd := gapScale_pos s p
  refine ⟨min μ₀ (min 1 (c * gapScale ν q R)), lt_min hμ₀
    (lt_min zero_lt_one (mul_pos hc hd)),?_⟩
  intro μ hμ
  obtain ⟨h₀,h₁⟩ := lt_min_iff.mp hμ.2
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h₁
  obtain ⟨l,hl,he,_,hg,_⟩ := hw μ ⟨hμ.1,h₀⟩
  have hgap : Band.kc ν q 0 - l ≤ gapScale ν q R * μ := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [hg,mul_le_mul_of_nonneg_right h₃.le hμ.1.le]
  have hpos := Band.kc_pos s p le_rfl (Band.Bstar_pos s p)
  have hl₀ : 0 < l := lt_trans (by positivity) hl.1
  obtain ⟨a,x,y,ha,hx,hm,_⟩ := Band.growing_mode s p hl₀ le_rfl hl.2
  have hsq : a ^ 2 = μ ^ 2 := ((hm.level s p ha hx).eq_tauSq s p hl₀ le_rfl).trans he
  have heq := (sq_eq_sq₀ ha.le hμ.1.le).mp hsq
  subst a
  exact ⟨l, ⟨⟨hμ.1,h₂.le⟩,hl.1.le,hl.2.le,hgap⟩, he, mode_sigma s p hl₀ hμ.1 hx hm,
    x,y,hx,hm⟩

namespace Tuned

variable (w : Tuned ν q R μ l)
include w

theorem pos (s : Scales q R ε) (p : Profile ε ν) : 0 < l := by
  have := Band.kc_pos s p le_rfl (Band.Bstar_pos s p)
  exact lt_of_lt_of_le (by positivity) w.lower

theorem gap_off (s : Scales q R ε) (p : Profile ε ν) (hk : μ < |k - 1|) :
    gapScale ν q R * μ ≤ |l * k - Band.kc ν q 0| := by
  have hd : 2 * gapScale ν q R ≤ l := by
    have h : gapScale ν q R ≤ 3 / 8 * Band.kc ν q 0 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h,w.lower]
  have h₁ := mul_le_mul_of_nonneg_right hd w.small.1.le
  have h₂ := mul_le_mul_of_nonneg_left hk.le (w.pos s p).le
  rcases le_total 1 k with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h₂
    exact le_trans (by linarith only [h₁,h₂,w.gap]) (le_abs_self _)
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at h₂
    rw [abs_sub_comm]
    exact le_trans (by linarith only [h₁,h₂,w.upper, mul_pos (gapScale_pos s p) w.small.1]) (le_abs_self _)

theorem bounds (s : Scales q R ε) (p : Profile ε ν) (hL : 1 ≤ L)
    (hk : k ∈ Ioc (0:ℝ) (7/2)) :
    l * k ≤ Band.kc ν q 0 * (7 / 2) ∧
      1 ≤ timeScale ν q * (L / μ) ∧
      l * k ≤ timeScale ν q * (L / μ) * (l * μ) ∧
      2 * L / (l * μ) ≤ timeScale ν q * (L / μ) := by
  have hl := w.pos s p
  have hμ := w.small.1
  have hL₀ := zero_lt_one.trans_le hL
  have ht := timeScale_ge ν q
  have hc₀ := Band.kc_pos s p le_rfl (Band.Bstar_pos s p)
  have ht₀ : 1 ≤ timeScale ν q := by linarith only [ht]
  refine ⟨mul_le_mul w.upper hk.2 hk.1.le hc₀.le, one_le_mul_of_one_le_of_one_le ht₀
    ((one_le_div hμ).mpr (w.small.2.trans hL)), ?_, ?_⟩
  · have h : k ≤ timeScale ν q * L :=
      (hk.2.trans ht).trans (le_mul_of_one_le_right (zero_le_one.trans ht₀) hL)
    refine (mul_le_mul_of_nonneg_left h hl.le).trans_eq ?_
    field_simp
  · have hb : 2 / l ≤ timeScale ν q :=
      (div_le_div_of_nonneg_left zero_le_two (by positivity) w.lower).trans (le_max_right _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ L / μ))
    exact le_of_eq (by field_simp)

theorem gap_valid (s : Scales q R ε) (p : Profile ε ν) :
    gapScale ν q R * μ ∈ Ioc (0:ℝ) 1 ∧ Band.kc ν q 0 + gapScale ν q R * μ ≤ R := by
  have hd := gapScale_pos s p
  have h := mul_le_of_le_one_right hd.le w.small.2
  have hle : gapScale ν q R ≤ R - Band.kc ν q 0 :=
    (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨⟨mul_pos hd w.small.1,h.trans (min_le_left _ _)⟩,by linarith only [h,hle]⟩

end Tuned

/-- The first inequality of `ev:short` for the true spectral projection
and every positive weight scale. The constant depends on the profile
alone. The time interval need not end at zero. -/
theorem short_inverse (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C > 0, ∀ {μ l L k a t r₀ : ℝ} {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν},
      Tuned ν q R μ l → 1 ≤ L → k ∈ Ioc (0:ℝ) (7/2) →
      Choice ν q (l*k) (l*μ) P Y → t - a ≤ 2 * L / (l * μ) → 0 < r₀ →
      ∀ hL : ContinuousOn (fun _ => atFrequency s p (l*k) 0) (Icc a t),
        FrozenEstimate hL P (l*k) (radius (l*μ) r₀) (C * cost L μ k) := by
  have hkc := Band.kc_pos s p le_rfl (Band.Bstar_pos s p)
  have hK : 0 ≤ Band.kc ν q 0 * (7 / 2) := by positivity
  obtain ⟨A,hA,hnear⟩ := near_profile s p hK
  obtain ⟨B,hB,hfar⟩ := far_profile s p
  let U := timeScale ν q
  let d := gapScale ν q R
  have hU : 0 < U := lt_of_lt_of_le (by norm_num) (timeScale_ge ν q)
  have hd : 0 < d := gapScale_pos s p
  let C := max (A * U ^ 2) (B * U / Real.sqrt d)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro μ l L k a t r₀ P Y w hL hk hP hlen hr₀ hcont
  have hl := w.pos s p
  have hμ := w.small.1
  have hL₀ := zero_lt_one.trans_le hL
  have hκ := mul_pos hl hk.1
  have hh := mul_pos hl hμ
  obtain ⟨h₁,h₂,h₃,h₄⟩ := w.bounds s p hL hk
  have hT := hlen.trans h₄
  have hρ : ∀ r ∈ Icc a t, 0 < radius (l*μ) r₀ r := fun _ _ => radius_pos hr₀ _ _
  rw [cost, abs_of_pos hk.1, ite_eq_left hk.2]
  split
  · have hg := hnear hκ h₁ hh hP h₂ h₃ hT hcont
    refine (hg.estimate r₀).mono hρ ?_
    refine (mul_le_mul_of_nonneg_left hT hg.coeff).trans ?_
    have hc : A * U ^ 2 ≤ C := le_max_left _ _
    change A * (U * (L / μ)) * (U * (L / μ)) ≤ C * (L / μ) ^ 2
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (L / μ))]
  · rename_i hfar'
    obtain ⟨hg,hR⟩ := w.gap_valid s p
    have hw := hfar hκ hh hP hg hR (w.gap_off s p (lt_of_not_ge hfar')) hcont
    refine (hw.estimate r₀).mono hρ ?_
    refine (mul_le_mul_of_nonneg_left hT hw.coeff).trans ?_
    have hc : B * U / Real.sqrt d ≤ C := le_max_right _ _
    change B / Real.sqrt (d * μ) * (U * (L / μ)) ≤ C * (L / μ / Real.sqrt μ)
    rw [Real.sqrt_mul hd.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ L / μ / Real.sqrt μ))
    exact le_of_eq (by field_simp)

/-- The unstarred estimate in `ev:short` when the spectral projection
is switched off. -/
theorem short_forward (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C > 0, ∀ {μ l k a t : ℝ},
      Tuned ν q R μ l → k ∈ Ioc (0:ℝ) (7/2) → Band.sigma ν q (l*k) 0 < l*μ →
      ∀ hL : ContinuousOn (fun _ => atFrequency s p (l*k) 0) (Icc a t),
        ∀ r ∈ Icc a t, ∀ u ∈ Icc r t,
          ‖Propagator.flow hL r u‖ ≤ C * (1 + (u - r)) * Real.exp (l*μ * (u - r)) := by
  have hkc := Band.kc_pos s p le_rfl (Band.Bstar_pos s p)
  have hK : 0 ≤ Band.kc ν q 0 * (7 / 2) := by positivity
  obtain ⟨C,hC,h⟩ := weak_profile s p hK
  refine ⟨C,hC,?_⟩
  intro μ l k a t w hk hσ hL r hr u hu
  have hl := w.pos s p
  have : 0 ≤ u - r := sub_nonneg.mpr hu.1
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (h (mul_pos hl hk.1) (mul_le_mul w.upper hk.2 hk.1.le hkc.le)
      (mul_pos hl w.small.1) hσ hL r hr u hu)

end GsqgSingular.Hyperplane
