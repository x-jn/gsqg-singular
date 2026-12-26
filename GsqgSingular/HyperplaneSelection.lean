module

public import GsqgSingular.HyperplaneCompare

@[expose] public section

/-!
# Two-interval estimates for the selected low-frequency solution

The loss in the early data and the junction error is an explicit
polynomial expression in the frequency-independent operator bounds,
the two lengths, the inverse dissipation rate, and the late source cost.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set GsqgSingular.Propagator
open Band (Scales Profile)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε a e t δ L μ l k η r₀ I J N C D G : ℝ}
variable {w : Schedule a t δ} {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}
variable {F : ℝ → Graph ν}

def transfer (b N a e t V G : ℝ) :=
  joiningLoss (startFactor b N) (Real.sqrt (factor b N))
    (e - a) V (2 * (G * (1 + (t - e))))

theorem Window.two_bounds (s : Scales q R ε) (p : Profile ε ν)
    (v : Window ν q R L μ l k η r₀ e w P Y)
    (hB : (w.evolution s p v.freq.1.le).Bounds N)
    (hL : ContinuousOn (fun _ => atFrequency s p (l*k) 0) (Icc e t))
    (hpert : Perturbation ((w.evolution s p v.freq.1.le).restrict v.join.1 le_rfl)
      hL P (l*k) (radius (l*μ) r₀) C D)
    (hG : 0 ≤ G) (hw : Band.sigma ν q (l*k) 0 < l*μ →
      ∀ r ∈ Icc e t, ‖flow hL e r‖ ≤ G * (1 + (r - e)) * Real.exp (l*μ * (r - e)))
    (hF : IntervalIntegrable F volume a t) (hi : 0 ≤ I) (hj : 0 ≤ J)
    (hI : ∀ᵐ r, r ∈ Icc a e → ‖F r‖ ≤ I)
    (hJ : StarSource (l*k) (radius (l*μ) r₀) e t J F) :
    TwoBounds a e t (2*C) (transfer (δ/2) N a e t (2*C) G)
      I J (radius (l*μ) r₀) (v.path s p hF) := by
  have hT := sub_nonneg.mpr v.join.1
  have ht := sub_nonneg.mpr v.join.2
  have hV := mul_nonneg zero_le_two hpert.coeff
  have hW : 0 ≤ 2 * (G * (1 + (t - e))) := by positivity
  have hl := v.tuned.pos s p
  have hκ := mul_pos hl v.freq.1
  have hh := mul_pos hl v.tuned.small.1
  have hρ := radius_pos v.pos (l*μ)
  have h₀ := startFactor_nonneg hB.pos N
  rw [Window.path]
  split
  · rename_i hsel
    have hb := projected_raw v.join hB v.choice.nonzero (v.plane s p)
      (v.choice.kernel s p hκ hh hsel) hpert hF hI hJ hj
    exact combine_projected h₀ (Real.sqrt_nonneg _) hT hV hW hi hj v.join (hρ e)
      (fun _ hr => radius_mono hh.le v.pos hr.1) hb.1 hb.2
  · rename_i hsel
    have hn := lt_of_not_ge hsel
    obtain ⟨rfl,rfl⟩ := v.choice.zero s p hκ hn
    have he := w.mean_plane s p v.freq.1.le v.join
    have hb := forward_raw v.join hB v.choice.nonzero he v.pos hpert hG (hw hn) hF hI hJ hj
    exact combine_forward h₀ (Real.sqrt_nonneg _) hT hV hW hi hj v.join
      (fun r _ => hρ r) hb.1 hb.2

/-- Estimates `ev:I` and `ev:J` for the actual prescribed solution. -/
theorem select (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C D G : ℝ, 0 < C ∧ 0 < D ∧ 0 < G ∧
    ∀ {a e t δ L μ l k η r₀ N I J : ℝ}
      {w : Schedule a t δ} {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν} {F : ℝ → Graph ν}
      (v : Window ν q R L μ l k η r₀ e w P Y),
      (w.evolution s p v.freq.1.le).Bounds N → C * cost L μ k * (D * η) ≤ 1 / 2 →
      ∀ hF : IntervalIntegrable F volume a t, 0 ≤ I → 0 ≤ J →
      (∀ᵐ r, r ∈ Icc a e → ‖F r‖ ≤ I) →
      StarSource (l*k) (radius (l*μ) r₀) e t J F →
      TwoBounds a e t (2 * C * cost L μ k) (transfer (δ/2) N a e t (2 * C * cost L μ k) G)
        I J (radius (l*μ) r₀) (v.path s p hF) := by
  obtain ⟨C,D,hC,hD,hpert⟩ := window_perturbation s p
  obtain ⟨G,hG,hweak⟩ := short_forward s p
  refine ⟨C,D,G,hC,hD,hG,?_⟩
  intro a e t δ L μ l k η r₀ N I J w P Y F v hB hsmall hF hi hj hI hJ
  have hL : ContinuousOn (fun _ => atFrequency s p (l*k) 0) (Icc e t) := continuousOn_const
  rw [mul_assoc 2 C]
  exact v.two_bounds s p hB hL (hpert v hsmall hL) hG.le
    (fun hσ => hweak v.tuned v.freq hσ hL e (left_mem_Icc.mpr v.join.2)) hF hi hj hI hJ

end GsqgSingular.Hyperplane
