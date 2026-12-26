/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierCoefficient
public import GsqgSingular.CarrierWave
public import Mathlib.Analysis.Analytic.ChangeOrigin

@[expose] public section

/-!
# Analyticity on the whole amplitude interval below the detuning

The upper limit on the amplitude in the time-dependent construction is
much smaller than μ. The reordering of the nonlinear potential already
works on the closed interval [−μ, μ], with no sign assumption.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Horizontal Horizontal.VerticalJet GraphKernel PacketBudget Finset Filter
open scoped ENNReal

variable {α ε ω μ Ω L r x y : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    {p : ℕ} {Z : Coeff} {D : coefficientData}

theorem evaluate_closed {m : ℕ} {X : ℕ × ℤ → ℝ} {C T : ℝ}
    (hμ : 0 ≤ μ) (hC : 0 ≤ C) (hT : 0 ≤ T) (hs : T*μ ≤ 1/2)
    (hX : ∀ z ∈ pairs p, 0 ≤ X z)
    (hM : ∀ n ≥ 2, ∀ v ∈ tuples p n,
      ‖term α ε ω φ Z v y‖ ≤ C * ((n:ℝ)+1)^m * ∏ i, X (v i))
    (hsmall : ∑ z ∈ pairs p, (1*μ)^z.1 * X z ≤ T*μ) (hr : |r| ≤ μ) (x : ℝ) :
    HasSum (correction α ε ω φ p Z r x y)
      (∑' n, evaluate p (phasedTerm α ε ω φ Z x y) r n) ∧
    Summable (evaluate p (phasedTerm α ε ω φ Z x y) r) := by

  let M : wordCost := fun _ v => ‖term α ε ω φ Z v y‖
  let U := phasedTerm α ε ω φ Z x y
  have hU (n) (_ : 2 ≤ n) (v) (_ : v ∈ tuples p n) :
      ‖U n v‖ ≤ M n v := (norm_phasedTerm v).le
  have h₀ (n) (_ : 2 ≤ n) (v) (_ : v ∈ tuples p n) : 0 ≤ M n v := norm_nonneg _
  have hr' : |r| ≤ 1 * μ := by simpa using hr
  have ha := (regroup hμ zero_le_one hC hT hs (wordMass_nonneg h₀) (wordMass_support p M)
    (word_row_bound hμ zero_le_one hC hX hM hsmall)).1
  obtain ⟨h₁,h₂,he⟩ := PacketBudget.potential_series hμ zero_le_one hr' hU ha
  refine ⟨?_,h₁⟩
  change HasSum _ (∑' n, evaluate p U r n)
  rw [he]
  apply h₂.hasSum.congr_fun
  intro j
  unfold U correction synth
  rw [coefficient_form,Complex.real_smul,Complex.ofReal_pow]

theorem actual_closed (H : Region α ε ω φ) (hω : ω ≤ Ω)
    (hμ : 0 < μ) (hu : μ ≤ 1)
    (hZ : ∀ j k, Regular ε (Z j k)) (hz : ∀ j, Z j 0 = 0)
    (hre : ∀ r x y, (displacement p Z r (x,y) : ℂ) = polynomial p Z r x y)
    (hD : ∀ b, ∀ a ∈ pairs p, 0 ≤ D b a)
    (hc : Controlled p ε μ Z D)
    (hs : 2 * waveRadius p 1 Ω D * μ ≤ 1/2)
    (hr : |r| ≤ μ) (x : ℝ) (hy : y ∈ domain ε) :

    HasSum (correction α ε ω φ p Z r x y)
      ((potentialChange α ω φ p Z r x y : ℂ) - polynomial p (line α ε ω φ Z) r x y) := by
  choose u hu' using fun z : ℕ × ℤ => hZ z.1 z.2 1
  have hval (z) (_ : z ∈ pairs p) : value 0 (u z) = Z z.1 z.2 := hu' z
  have hM := (entry_sum H hω hμ hu hD hc hval hr).trans (entry_threshold hμ.le hs)
  have hsmall := small_of_entries H hZ hz hre hval hM x hy
  have hi := Carrier.potential_series H hZ hz hre
    hy (by norm_num : (1:ℝ)/16 ≤ 1) hsmall
  obtain ⟨Q,hq⟩ := signed_profileJet H.profile 1
  let t := highFactor p 1 Ω D 0
  have ht : 1 ≤ t := one_le_high _ _ _ _ _
  have ht' : 0 ≤ waveRadius p 1 Ω D :=
    firstRadius_nonneg zero_le_one (lifted_nonneg Ω hD 0)
  have hb : waveRadius p 1 Ω D * μ ≤ 1/2 := by linarith
  have hm := wave_input H hω (B := 1) zero_le_one hD hμ hu hc (m := 0) hval
  have hn : 0 ≤ tameConstant (H.data (by decide : 0 < 1) hq) t :=
    tameConstant_nonneg _ ht

  have ha := evaluate_closed (m := 1) (X := mixedEntry (by decide : 0 < 1) t ω u)
    (α := α) (ε := ε) (ω := ω) (φ := φ) (Z := Z) (y := y) hμ.le hn ht' hb
    (fun a _ => mixed_nonneg (by decide : 0 < 1) ht H.scale u a)
    (fun n hn v hv => kernel_term H (by decide : 0 < 1) hq ht hval hv (by omega) y)
    hm hr x
  have he := ha.1
  simp_rw [evaluate_eq] at he
  rw [←hi.tsum_eq]
  exact he

theorem analytic_closed {g : ℝ → ℝ} {a : ℕ → ℝ} (hμ : 0 < μ)
    (hs : ∀ r, |r| ≤ μ → HasSum (fun j => r^j * a j) (g r)) :
    HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℝ a) 0 (ENNReal.ofReal μ) := by
  refine ⟨?_,ENNReal.ofReal_pos.mpr hμ,?_⟩
  · rw [ENNReal.ofReal]
    apply FormalMultilinearSeries.le_radius_of_tendsto (l := 0)
    have ht := (hs μ (abs_of_pos hμ).le).summable.tendsto_atTop_zero.norm
    simpa only [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal' μ, max_eq_left hμ.le, norm_mul,
      norm_pow,Real.norm_of_nonneg hμ.le,norm_zero,mul_comm] using ht
  intro r hr
  rw [Metric.mem_eball,edist_dist,dist_zero_right,Real.norm_eq_abs,
    ENNReal.ofReal_lt_ofReal_iff hμ] at hr
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add,mul_comm]
    using hs r hr.le

theorem Solution.nonlinear_analytic (s : Solution α ε ω μ φ f p Z)
    (H : Region α ε ω φ) (hω : ω ≤ Ω)
    (hμ : 0 < μ) (hu : μ ≤ 1)
    (hf : Band.SmoothWave ε φ (α-1) ω μ f)
    (R : Resolves α ε ω μ φ)
    (hD : ∀ b, ∀ a ∈ pairs p, 0 ≤ D b a)
    (hc : Controlled p ε μ Z D)
    (hs : 2 * waveRadius p 1 Ω D * μ ≤ 1/2)
    (x : ℝ) (hy : y ∈ domain ε) :
    HasFPowerSeriesOnBall (nonlinearChange α ε ω φ p Z x y)
      (FormalMultilinearSeries.ofScalars ℝ (fun j => (synth (form α ε ω φ p Z) j x y).re))
      0 (ENNReal.ofReal μ) := by
  apply analytic_closed hμ
  intro r hr
  have ha := Complex.reCLM.hasSum (actual_closed H hω hμ hu s.regular (s.mean H R)
    (s.real H R hf) hD hc hs hr x hy)
  simpa only [correction,nonlinearChange,displacement,Complex.reCLM_apply,Complex.sub_re,
    Complex.ofReal_re,← Complex.ofReal_pow,Complex.re_ofReal_mul] using ha

theorem analytic_interval {R ρ B c : ℝ} {h : Band.Bump ε φ}
    {C₂ C₁ CQ : ℕ → ℕ → ℝ} (hD : ∀ b, ∀ a ∈ pairs p, 0 ≤ D b a) :
    ∀ᶠ L : ℝ in atTop, ∀ ω f Z,
      WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ ω f Z →
      ∀ x, ∀ y ∈ domain ε, ∀ r, |r| ≤ L^(-78:ℝ) →
        AnalyticAt ℝ (nonlinearChange α ε ω φ p Z x y) r := by
  filter_upwards [PacketBudget.threshold (2 * waveRadius p 1 Ω D),eventually_gt_atTop 1]
    with L hL hL' ω f Z w x y hy r hr
  obtain ⟨H,_,hω,_,_,_,hf,_,hR,s,hc,_⟩ := w
  have hμ := Real.rpow_pos_of_pos (zero_lt_one.trans hL') (-40:ℝ)
  have hu : L^(-40:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL'.le (by norm_num)
  apply (s.nonlinear_analytic H hω hμ hu hf hR hD hc hL.2 x hy).analyticAt_of_mem
  rw [Metric.mem_eball,edist_dist,dist_zero_right,Real.norm_eq_abs,
    ENNReal.ofReal_lt_ofReal_iff hμ]
  exact hr.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hL' (by norm_num))

end GsqgSingular.Carrier
