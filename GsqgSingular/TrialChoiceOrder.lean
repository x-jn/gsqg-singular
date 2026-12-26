/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceRatio

@[expose] public section

/-! # Logarithmic gains on the class of admissible clocks -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.TrialChoice

open MeasureTheory Horizontal.VerticalJet
open LateGraph Propagator Hyperplane Carrier
open StripProfile (waveDegree)
open FirstScale (duration)
open Band (density both JetBound SmoothWave)
open PacketBudget (coefficientData)
open scoped ComplexConjugate RealInnerProductSpace

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

variable {α ε R L E B ρ c₀ d C : ℝ} {φ : ℝ → ℝ} {M m p b c : ℕ}
    {H : ℕ → ℝ} {D : coefficientData} {C₂ C₁ CQ : ℕ → ℕ → ℝ}
    {w : StripProfile α ε φ} {σ : Band.Scales (α-1) R ε}
    [IsProbabilityMeasure (density φ)]

variable (W : Frozen w σ p M m b c E B ρ c₀ d C H D C₂ C₁ CQ L)

/-- Every entry uses one and the same orbit at the two endpoints. -/
def logarithmicGains : Set ℝ :=
  {k | ∃ (A : Motion L E) (X : ℝ → FullGraph (density φ)),
    A.f = W.l ∧ A.c₀ = c₀ ∧
    A.schedule.GraphPrincipal σ w.bump.profile zero_le_one
      (principalProjection W.x W.y) (modeTerminal W.x W.y)
      (graphMap σ w.bump.profile (W.z • growing W.x W.y)) ((L^78)⁻¹) X ∧
    0 < ‖X A.s‖ ∧ 0 < ‖X 0‖ ∧
    k = Real.log (‖X 0‖ / ‖X A.s‖) / L}

theorem Frozen.rate_lower {k u : ℝ} (hd : 0 < d)
    (hprice : scaleQ L ^ waveDegree α M ⌈E⌉₊ ≤ Real.exp ((2*c₀-k)*L))
    (hQ : scaleQ L ^ (-(1/4):ℝ) ≤ d/2)
    (hu : u*L ≤ Real.log (d/2) + k*L) :
    u ∈ lowerBounds (logarithmicGains W) := by
  rintro _ ⟨A,X,hf,hr,hX,hx,hy,rfl⟩
  obtain ⟨Y,_,huniq,_⟩ := W.principal A hf hr
  obtain ⟨_,Z,hZ,_,_,_,_,hgain⟩ := W.gain hprice hQ hd A hf hr
  have he := (huniq X hX).trans (huniq Z hZ).symm
  rw [← he (left_mem_Icc.mpr A.negative.le),← he (right_mem_Icc.mpr A.negative.le)] at hgain
  apply (le_div_iff₀ A.positive).mpr
  apply hu.trans
  simpa only [Real.log_mul (half_pos hd).ne' (Real.exp_pos (k*L)).ne', Real.log_exp]
    using Real.log_le_log (mul_pos (half_pos hd) (Real.exp_pos _)) hgain

theorem eventually_price (α : ℝ) (M : ℕ) (E : ℝ) (hd : 0 < d) {u : ℝ} (hu : u < 2*c₀) :
    ∀ᶠ L : ℝ in atTop, ∃ k : ℝ,

      scaleQ L ^ waveDegree α M ⌈E⌉₊ ≤ Real.exp ((2*c₀-k)*L) ∧
      scaleQ L ^ (-(1/4):ℝ) ≤ d/2 ∧
      u*L ≤ Real.log (d/2) + k*L := by
  obtain ⟨k,hk,hk'⟩ := exists_between hu
  have hlim := (tendsto_rpow_neg_atTop (show (0:ℝ)<1/4 by norm_num)).comp scaleQ_tendsto
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hd)),
    scale_vs_exp (waveDegree α M ⌈E⌉₊ : ℝ) (sub_pos.mpr hk'),
    eventually_ge_atTop (-Real.log (d/2)/(k-u))] with L hq hp hL
  rw [Real.rpow_natCast] at hp
  refine ⟨k,hp,le_of_lt hq,?_⟩
  linarith only [(div_le_iff₀ (sub_pos.mpr hk)).mp hL]

theorem Frozen.rate_affine {γ : ℝ}
    (A : Motion L E) (hf : A.f = W.l) (hr : A.c₀ = c₀)
    (hs : A.s = -γ*duration c₀ W.l L - 1) :
    normalFactor W A = Real.exp (γ*c₀*L + W.l * scaleMu L) := by
  have h : W.l * scaleMu L * duration c₀ W.l L = c₀ * L := by
    rw [← growth_eq,← hf,← hr]
    exact A.growth_duration α b c
  rw [normalFactor,abs_of_neg A.negative,hs]
  congr 1
  linear_combination γ * h

end GsqgSingular.TrialChoice
