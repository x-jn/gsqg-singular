module

public import GsqgSingular.HyperplaneWaveBounds

@[expose] public section

/-!
# The actual principal solution at k = 1

The positive-frequency real pair is allowed any real normalization.
The error bounds are homogeneous in that normalization. No regularity
of the two coordinates beyond the energy norm is used.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Filter Set
open Band (Scales Profile Space)
open FirstScale (duration)
open scoped RealInnerProductSpace

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε a b l μ r₀ c₀ : ℝ}
variable {x y : Space ν}

def principalProjection (x y : Space ν) : Graph ν →L[ℝ] Graph ν :=
  project (pairRotation _) (growing x y) (modeTerminal x y)

theorem principal_choice (hμ : 0 < μ) (hx : ⟪Band.e ν,x⟫ = 1)
    (hm : Band.Mode ν q l 0 μ x y) :
    Choice ν q (l*1) (l*μ) (principalProjection x y) (modeTerminal x y) := by
  rw [mul_one]
  have h := Choice.band (h := l*μ) hμ hx hm
  simpa only [principalProjection,bandProjection,bandTerminal,ite_eq_left le_rfl] using h

theorem principal_solution (s : Scales q R ε) (p : Profile ε ν)
    (w : Schedule a 0 b) (ha : a ≤ 0) (hl : 0 < l) (hμ : 0 < μ)
    (hx : ⟪Band.e ν,x⟫ = 1) (hm : Band.Mode ν q l 0 μ x y) (z r₀ : ℝ) :
    let S := w.evolution s p zero_le_one
    let g := z • growing x y
    let Y := modeTerminal x y
    let P := principalProjection x y
    S.Principal P Y g r₀ (S.wave Y g r₀) ∧
      ∀ X, S.Principal P Y g r₀ X → EqOn X (S.wave Y g r₀) (Icc a 0) := by
  intro S g Y P
  have hx' : x ≠ 0 := by intro he; simp [he] at hx
  have he := mode_eigenpair s p hl le_rfl hμ hx' hm
  have hy : Y ≠ 0 := modeTerminal_ne hx' _
  have hp : ∀ w, P w = 0 ↔ bracket S.J Y w = 0 := fun _ => project_zero he.pair
  have hg : P g = g := by
    unfold P g principalProjection
    rw [map_smul,project_apply,div_self he.pair,one_smul]
  exact ⟨Evolution.principal ha hy hp hg r₀,fun _ hv => hv.unique ha hy hp hg⟩

/-- The two energy estimates of `ev:wave`, including the estimates on
the extended window used for the vertical derivatives. The parameter z
can be negative and need not be chosen independently of L. -/
theorem principal_energy (s : Scales q R ε) (p : Profile ε ν) (E : ℝ)
    (hc : c₀ ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ L : ℝ in atTop, ∀ {l a : ℝ} {lam B : ℝ → ℝ} {x y : Space ν},
      Tuned ν q R (scaleMu L) l → ⟪Band.e ν,x⟫ = 1 → Band.Mode ν q l 0 (scaleMu L) x y →
      ∀ (h : TimeChange.Evolution a (scaleQ L) (duration c₀ l L) l E lam B) (z : ℝ),
      let S := (clockSchedule h (scaleQ_pos L)).evolution s p zero_le_one
      let g := z • growing x y
      let r₀ := (L ^ 78)⁻¹
      WaveBounds a (-2 * duration c₀ l L) (-duration c₀ l L) (scaleQ L)
        (scaleQ L ^ (30*⌈E⌉₊+200)) (radius (l*scaleMu L) r₀)
        g (S.wave (modeTerminal x y) g r₀) := by
  obtain ⟨C,D,hC,hD,hpert⟩ := window_perturbation s p
  filter_upwards [eventually_ge_atTop (1:ℝ),wave_defect hC hD,cost_small C D,
    wave_tail (30*⌈E⌉₊+200) hc.1,junction_losses s p ⌈E⌉₊] with L hL hd hs ht hu
  intro l a lam B x y v hx hm h z S g r₀
  let w := clockSchedule h (scaleQ_pos L)
  let d := -2 * duration c₀ l L
  have hl := v.pos s p
  have hh := mul_pos hl v.small.1
  have htime := (scale_duration hl hL hc).1
  have he := clock_join hl hL hc
  have hd₀ : d ≤ 0 := he.1.trans he.2
  have hw := principal_choice v.small.1 hx hm
  have W := clock_window s p v hL hc h (left_mem_Icc.mpr hd₀)
    (by norm_num : (1:ℝ) ∈ Ioc 0 (7/2)) hw
  have hlen : 0 - a ≤ scaleQ L ^ 2 := by
    rw [zero_sub]
    exact (neg_le_abs a).trans h.length
  obtain ⟨N,hN,_,hJ⟩ := hu w zero_le_one (by norm_num) W.join hlen
    (clock_bound h (scaleQ_ge_one L) htime.le)
  have hL' : ContinuousOn (fun _ => atFrequency s p (l*1) 0) (Icc d 0) := continuousOn_const
  have hP := hpert W (hs 1) hL'
  have hx' : x ≠ 0 := by intro he; simp [he] at hx
  have hpair := mode_eigenpair s p hl le_rfl v.small.1 hx' hm
  have hgen : atFrequency s p (l*1) 0 g = (l*scaleMu L) • g := by
    unfold g
    rw [mul_one,map_smul,atFrequency,hpair.grow,smul_comm]
  have hp : ∀ X, principalProjection x y X = 0 ↔ bracket S.J (modeTerminal x y) X = 0 :=
    fun _ => project_zero hpair.pair
  have hj := wave_raw W.join hN hw.nonzero (W.plane s p) hp hP hgen
  exact combine_wave (scaleQ_ge_one L) (radius_pos W.pos _) (radius_mono hh.le W.pos)
    he (startFactor_nonneg hN.pos N) (Real.sqrt_nonneg _) hJ (hd 1) (ht hl W.pos) hj.1 hj.2

/-- A normalized graph has energy-space norm at most one. -/
theorem Graph.norm_le_one (g : Graph ν)
    (h : ∀ᵐ r ∂ν, g.fst r ^ 2 + g.snd r ^ 2 ≤ 1) : ‖g‖ ≤ 1 := by
  have hx := (Lp.memLp g.fst).integrable_sq
  have hy := (Lp.memLp g.snd).integrable_sq
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [WithLp.prod_norm_sq_eq_of_L2,← Band.mass_space,← Band.mass_space,Band.mass,Band.mass,
    ← integral_add hx hy]
  refine (integral_mono_ae (hx.add hy) (integrable_const (1:ℝ)) h).trans_eq ?_
  simp

omit [IsProbabilityMeasure ν] in
/-- The approximation gives a lower bound throughout J, including the
actual terminal norm, with the same error as in the late upper bound. -/
theorem WaveBounds.lower {a d e Q T : ℝ} {ρ : ℝ → ℝ} {g : Graph ν} {X : ℝ → Graph ν}
    (v : WaveBounds a d e Q T ρ g X) (hρ : ∀ r, 0 < ρ r) (r : ℝ) (hr : r ∈ Icc e 0) :
    (1 - Q ^ (-(1/3):ℝ)) * ‖g‖ * ρ r ≤ ‖X r‖ := by
  have h := norm_le_norm_sub_add (ρ r • g) (X r)
  rw [norm_sub_rev,norm_smul,Real.norm_eq_abs,abs_of_pos (hρ _)] at h
  linarith only [h,v.late _ hr]

/-- The frequency and eigendirections are chosen before all exterior
parameters. The solution meets both endpoint conditions and is unique
on the closed interval. -/
theorem moving_wave (s : Scales q R ε) (p : Profile ε ν) (E : ℝ)
    (hc : c₀ ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ L : ℝ in atTop, ∃ (l : ℝ) (x y : Space ν),
      Tuned ν q R (scaleMu L) l ∧ ⟪Band.e ν,x⟫ = 1 ∧ Band.Mode ν q l 0 (scaleMu L) x y ∧
      Band.sigma ν q l 0 = l * scaleMu L ∧
      ∀ {a : ℝ} {lam B : ℝ → ℝ}
        (h : TimeChange.Evolution a (scaleQ L) (duration c₀ l L) l E lam B) (z : ℝ),
      let S := (clockSchedule h (scaleQ_pos L)).evolution s p zero_le_one
      let g := z • growing x y
      let r₀ := (L ^ 78)⁻¹
      let Y := modeTerminal x y
      let P := principalProjection x y
      let X := S.wave Y g r₀
      S.Principal P Y g r₀ X ∧
      (∀ W, S.Principal P Y g r₀ W → EqOn W X (Icc a 0)) ∧
      WaveBounds a (-2 * duration c₀ l L) (-duration c₀ l L) (scaleQ L)
        (scaleQ L ^ (30*⌈E⌉₊+200)) (radius (l*scaleMu L) r₀) g X := by
  filter_upwards [eventually_ge_atTop (1:ℝ),wave_large s p,principal_energy s p E hc]
    with L hL hw hb
  obtain ⟨l,v,_,hσ,x,y,hx,hm⟩ := hw
  refine ⟨l,x,y,v,hx,hm,hσ,?_⟩
  intro a lam B h z S g r₀ Y P X
  have ha : a ≤ 0 := by linarith only [h.start,(scale_duration (v.pos s p) hL hc).1]
  have hs := principal_solution s p (clockSchedule h (scaleQ_pos L)) ha (v.pos s p)
    v.small.1 hx hm z r₀
  exact ⟨hs.1,hs.2,hb v hx hm h z⟩

end GsqgSingular.Hyperplane
