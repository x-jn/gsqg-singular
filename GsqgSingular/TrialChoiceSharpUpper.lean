/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceOrder

@[expose] public section

/-! # Logarithmic upper estimate at the edge of the double time window -/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.TrialChoice

theorem growth_upper {δ η p V l μ U c₀ L k Y : ℝ}
    (hL : 1 ≤ L) (hV : 0 < V)
    (hd : δ ∈ Icc (0:ℝ) 1) (he : η ∈ Icc (0:ℝ) 1)
    (hp : 0 ≤ p) (hp' : p ≤ V * L^40)
    (hl : l*μ ≤ U) (hv : 4 * V * Real.exp U ≤ L)
    (hb : L^41 ≤ Real.exp ((k-2*c₀)*L)) (hy : 0 < Y)
    (h : Y ≤ (1+δ)*(1+η)*(p*Real.exp (2*c₀*L + l*μ))) :
    Real.log Y / L ≤ k := by
  have h₁ := zero_lt_one.trans_le hL
  have h₂ : (1+δ)*(1+η) ≤ 4 :=
    (mul_le_mul (add_le_add le_rfl hd.2) (add_le_add le_rfl he.2)
      (add_nonneg zero_le_one he.1) (by norm_num)).trans (by norm_num)
  have hb' : Y ≤ Real.exp (k*L) := by
    calc
      _ ≤ 4 * (V * L^40 * Real.exp (2*c₀*L + U)) :=
        h.trans (mul_le_mul h₂ (mul_le_mul hp'
          (Real.exp_le_exp.mpr (add_le_add le_rfl hl))
          (Real.exp_pos _).le (by positivity)) (by positivity) (by norm_num))

      _ = (4 * V * Real.exp U) * L^40 * Real.exp (2*c₀*L) := by
        rw [Real.exp_add]; ring
      _ ≤ L * L^40 * Real.exp (2*c₀*L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (by positivity))
          (Real.exp_pos _).le
      _ = L^41 * Real.exp (2*c₀*L) := by ring
      _ ≤ Real.exp ((k-2*c₀)*L) * Real.exp (2*c₀*L) :=
        mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  exact (div_le_iff₀ h₁).mpr ((Real.log_le_log hy hb').trans_eq (Real.log_exp _))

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

theorem Frozen.rate_upper {V k : ℝ}
    (hd : 0 < d) (hQ : scaleQ L ^ (-(1/4):ℝ) ≤ d/2)
    (hV : 0 < V) (hp : ‖principalProjection W.x W.y‖ ≤ V * L^40)
    (hv : 4 * V * Real.exp (Band.kc (density φ) (α-1) 0) ≤ L)
    (hb : L^41 ≤ Real.exp ((k-2*c₀)*L))
    (A : Motion L E) (hf : A.f = W.l) (hr : A.c₀ = c₀)
    (hs : A.s = -2*duration c₀ W.l L - 1) (h : GoodDual W A) :
    ∃ r ∈ logarithmicGains W, r ≤ k := by
  have hL := A.positive
  have hq := scaleQ_pos L

  have hδ : terminalRatio d L ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by positivity) hd.le,(div_le_one hd).mpr (hQ.trans (half_le_self hd.le))⟩
  have hη : dualRatio L ∈ Icc (0:ℝ) 1 :=
    ⟨inv_nonneg.mpr (sq_nonneg _),inv_le_one_of_one_le₀ (one_le_pow₀ (scaleQ_ge_one L))⟩
  have hprice : scaleQ L ^ waveDegree α M ⌈E⌉₊ ≤ Real.exp ((2*c₀-c₀)*L) := by
    rw [show 2*c₀-c₀ = c₀ by ring]
    exact W.pay
  obtain ⟨X,hX,hU,hx,_,hy⟩ := W.amplified hprice A hf hr hQ hd
  have h₀ : 0 < ‖X 0‖ := lt_of_lt_of_le (by positivity) hy
  have hz := (W.ratio hd (hQ.trans (half_le_self hd.le)) A h hX hU hx).2
  rw [W.rate_affine A hf hr hs] at hz
  have hl := (mul_le_of_le_one_right (W.tuned.pos σ w.bump.profile).le
    W.tuned.small.2).trans W.tuned.upper
  exact ⟨_,⟨A,X,hf,hr,hX,hx,h₀,rfl⟩,
    growth_upper W.large hV hδ hη (norm_nonneg _) hp hl hv hb (div_pos h₀ hx) hz⟩

end GsqgSingular.TrialChoice
