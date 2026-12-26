/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.Local
public import GsqgSingular.VariableRate

@[expose] public section

/-! # Long smooth time as the active term vanishes -/

noncomputable section
open Set Filter
open scoped ENNReal Topology

namespace GsqgSingular
namespace LogRate

open Galerkin

private theorem barrier {S M : ℝ} {E : ℝ → ℝ}
    (hi : E 0 < M) (hc : ContinuousOn E (Icc 0 S))
    (hd : ∀ t ∈ Ioo 0 S, E t < M → ∃ d, HasDerivAt E d t ∧ d ≤ 0)
    {t : ℝ} (ht : t ∈ Icc 0 S) : E t < M := by
  by_contra! h
  have hk : IsCompact {z ∈ Icc 0 S | M ≤ E z} :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le continuousOn_const hc) fun _ hz => hz.1
  obtain ⟨r, hr, hleast⟩ := hk.exists_isLeast ⟨t, ht, h⟩
  have hr₀ := hr.1.1
  have hr₁ := hr.1.2
  have hder (z) (hz : z ∈ interior (Icc 0 r)) :
      ∃ d, HasDerivAt E d z ∧ d ≤ 0 := by
    rw [interior_Icc] at hz
    have hz' : z ∈ Ioo 0 S := ⟨hz.1, hz.2.trans_le hr₁⟩
    exact hd z hz' (lt_of_not_ge fun he =>
      hz.2.not_ge (hleast ⟨Ioo_subset_Icc_self hz', he⟩))
  have ha : AntitoneOn E (Icc 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) (hc.mono (Icc_subset_Icc_right hr₁))
    · intro z hz
      obtain ⟨_, hd', _⟩ := hder z hz
      exact hd'.differentiableAt.differentiableWithinAt
    · intro z hz
      obtain ⟨_, hd', hn⟩ := hder z hz
      exact hd'.deriv.trans_le hn
  exact hi.not_ge (hr.2.trans (ha (left_mem_Icc.mpr hr₀) (right_mem_Icc.mpr hr₀) hr₀))

def speed (α : ℝ) : ℝ := (2 - α) * 1024 * Wiener.embedding

theorem speed_nonneg {α : ℝ} (hu : α ≤ 2) : 0 ≤ speed α :=
  mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (by norm_num)) Wiener.embedding_pos.le

variable {α S T P : ℝ} {f : Field} {θ : Path} {u : Velocity}

/-- We spend at most one order to keep the H⁴ norm strictly below P. -/
theorem controlled (hα : 1 < α) (hu : α ≤ 2) (h : Solves α f S θ u)
    (hP : Real.sqrt (energy 5 (fourier f)) < P) (hS : speed α * P * S ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    Real.sqrt (hsEnergy 4 (fourier (θ t))) < P := by
  let B := speed α * P
  have hp : 0 < P := (Real.sqrt_nonneg _).trans_lt hP
  have hB : 0 ≤ B := mul_nonneg (speed_nonneg hu) hp.le
  let E (r : ℝ) := energy (5 - B * r) (fourier (θ r))
  have hi : E 0 < P ^ 2 := by
    simp only [E, mul_zero, sub_zero, h.initial]
    nlinarith only [Real.sq_sqrt (energy_nonneg 5 (fourier f)),
      mul_pos (sub_pos.mpr hP) (add_pos_of_pos_of_nonneg hp (Real.sqrt_nonneg (energy 5 (fourier f))))]
  have hc : ContinuousOn E (Icc 0 S) := by
    intro r hr
    obtain ⟨_, hd, _⟩ := differential hα hu h hB hS hr
    exact hd.continuousWithinAt
  have hd (r) (hr : r ∈ Ioo 0 S) (he : E r < P ^ 2) :
      ∃ d, HasDerivAt E d r ∧ d ≤ 0 := by
    obtain ⟨d, hd, hb⟩ := differential hα hu h hB hS (Ioo_subset_Icc_self hr)
    have he' : Real.sqrt (E r) ≤ P := (Real.sqrt_le_iff.mpr ⟨hp.le, he.le⟩)
    exact ⟨d, hd.hasDerivAt (Icc_mem_nhds hr.1 hr.2),
      hb.trans (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (mul_le_mul_of_nonneg_left he' (speed_nonneg hu))) (cost_nonneg _ _))⟩
  obtain ⟨hlo, hhi⟩ := order_bounds hB hS ht
  exact (Real.sqrt_lt' hp).mpr
    ((hs4_le hlo hhi (Synthesis.moments (Lifetime.slice h ht))).trans_lt (barrier hi hc hd ht))

/-- At any finite maximal time the scaled initial norm times the
lifespan is at least one. The formula includes the inactive endpoint. -/
theorem necessary (hα : 1 < α) (hu : α ≤ 2) (hf : SmoothPeriodic f)
    (hl : lifetime α f = ENNReal.ofReal T) :
    1 ≤ speed α * Real.sqrt (energy 5 (fourier f)) * T := by
  obtain ⟨θ, u, hm, hd⟩ := localTheory hα hu f hf
  have ht : 0 < T := ENNReal.ofReal_pos.mp (hm.positive.trans_eq hl)
  have hs (r : ℝ) (hr : 0 < r) (hrT : r < T) : Solves α f r θ u :=
    hm.solves _ hr (((ENNReal.ofReal_lt_ofReal_iff ht).mpr hrT).trans_eq hl.symm)
  have reg (r : ℝ) (hr : 0 < r) (hrT : r < T) : UniformDecay.Regular r θ :=
    ⟨hr, (hs r hr hrT).smooth, (hs r hr hrT).periodic⟩
  by_contra! h
  let x := Real.sqrt (energy 5 (fourier f))
  have hc : Continuous (fun p : ℝ => speed α * p * T) := by fun_prop
  have ho : ∀ᶠ p in 𝓝[>] x, speed α * p * T < 1 :=
    (hc.continuousAt.continuousWithinAt (s := Ioi x)).eventually (gt_mem_nhds h)
  have hright : ∀ᶠ p in 𝓝[>] x, x < p := self_mem_nhdsWithin
  obtain ⟨P, hP, hPT⟩ := (hright.and ho).exists
  have hp : 0 < P := (Real.sqrt_nonneg _).trans_lt hP
  obtain ⟨t, htm, ha⟩ := Wiener.arbitrarily_large hα hu ht reg (hd T hl) ht
    (Wiener.embedding * P)
  have ht₀ : 0 < t := (le_max_left _ _).trans_lt htm.1
  have hsol := hs t ht₀ htm.2
  have hst : speed α * P * t ≤ 1 :=
    (mul_le_mul_of_nonneg_left htm.2.le (mul_nonneg (speed_nonneg hu) hp.le)).trans hPT.le
  have hlt := controlled hα hu hsol hP hst (right_mem_Icc.mpr ht₀.le)
  exact ha.not_ge ((Wiener.le_h4_of_smooth hα hu
    (Lifetime.slice hsol (right_mem_Icc.mpr ht₀.le))).trans
    (mul_le_mul_of_nonneg_left hlt.le Wiener.embedding_pos.le))

end LogRate

/-- A smooth solution with a prescribed initial field survives any
closed interval strictly below the explicit, endpoint-sensitive bound. -/
theorem smoothTime {α S : ℝ} {f : Field} (hα : 1 < α) (hu : α ≤ 2)
    (hf : SmoothPeriodic f) (hS : 0 < S)
    (h : (2 - α) * 1024 * Wiener.embedding *
      Real.sqrt (Real.exp 5 * hsEnergy 5 (fourier f)) * S < 1) :
    ExistsThrough α f S := by
  rw [through_iff hα hu hf hS]
  by_contra! hs
  have hn := (hs.trans_lt ENNReal.ofReal_lt_top).ne
  have hl := (ENNReal.ofReal_toReal hn).symm
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  rw [ENNReal.toReal_ofReal hS.le] at ht
  rw [← LogRate.energy_five] at h
  exact h.not_ge ((LogRate.necessary hα hu hf hl).trans
    (mul_le_mul_of_nonneg_left ht (mul_nonneg (LogRate.speed_nonneg hu) (Real.sqrt_nonneg _))))

end GsqgSingular
