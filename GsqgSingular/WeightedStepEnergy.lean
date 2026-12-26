/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepPair

@[expose] public section

/-!
# Weighted energy of the selected full graph

The projection and terminal vector are fixed before the exterior path
is supplied. The path is fixed before the source is supplied. Both
statements are uniform in all positive frequencies in their ranges.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane
open Band (Scales Profile)
open FirstScale (growth duration)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε : ℝ}
    (σ : Scales q R ε) (p : Profile ε ν)

/-- A common exponent in the early energy term for all frequencies. -/
def earlyExp (E : ℝ) (b : ℕ) := 31 * ⌈E⌉₊ + b + 202

private theorem double_bound {L P k Q C a i : ℝ} {b d : ℕ}
    (hQ : 2 ≤ Q) (hi : 0 ≤ i) (hd : d+1 ≤ b) :
    2 * (C * linearCost L P k * (1/L^78) * a + Q^d * i) ≤
      2 * C * linearCost L P k * (1/L^78) * a + Q^b * i := by
  have hq : 1 ≤ Q := by linarith
  have hq₀ := zero_lt_one.trans_le hq
  have hc : 2 * Q^d ≤ Q^b :=
    (mul_le_mul_of_nonneg_right hQ (by positivity : 0 ≤ Q^d)).trans
      ((pow_succ' Q d).symm.le.trans (pow_le_pow_right₀ hq hd))
  rw [mul_add,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc 2 (Q^d)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hi)

/-- The low modes include the terminal constraint and its continuation.
The spectral choice depends on the tuned endpoint and the frequency alone. -/
theorem moving_low_full (M : ℕ) (E : ℝ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop,
      ∀ {f k : ℝ}, Tuned ν q R (scaleMu L) f → k ∈ Ioc (0:ℝ) (7/2) →
      ∃ U Y, Choice ν q (f*k) (f * scaleMu L) U Y ∧
        ∀ {s₀ c₀ : ℝ} {lam B : ℝ → ℝ}, c₀ ∈ Ioc (0:ℝ) 1 →
        ∀ h : TimeChange.Evolution s₀ (scaleQ L) (duration c₀ f L) f E lam B,
        ∃ v : Window ν q R L (scaleMu L) f k (Real.sqrt (scaleQ L))⁻¹ ((L^78)⁻¹)
          (-duration c₀ f L) (clockSchedule h (scaleQ_pos L)) U Y,
        ∀ {N : ℝ → FullGraph ν} {P a aI : ℝ} {b : ℕ},
          1 ≤ P → 0 ≤ a → 0 ≤ aI → 30*⌈E⌉₊+200 ≤ b →
          ∀ hN : IntervalIntegrable N volume s₀ 0,
          let S := duration c₀ f L
          let Q := scaleQ L
          let ω := Q^b * amplitude (1/L^78) (growth f L) (-S)
          (∀ᵐ r ∂volume.restrict (Icc s₀ (-S)),
            Real.exp (movingRadius f P Q S r * k) * (1 + |k|)^M *
              ‖N r‖ ≤ 2 * ω * aI) →
          (∀ᵐ r ∂volume.restrict (Icc (-S) 0),
            Real.exp (movingRadius f P Q S r * k) * (1 + |k|)^M *
              ‖N r‖ ≤ (1/L^78) * amplitude (1/L^78) (growth f L) r * a) →
          let X := v.fullPath σ p hN
          let V := vSup (-(Q^2)) (movingRadius f P Q S) (energyWeight ω (1/L^78) (growth f L) S)
            M k (extendLeft s₀ (pairPath σ p X))
          0 ≤ V ∧ V ≤ C * linearCost L P k * (1/L^78) * a +
            Q^(earlyExp E b) * aI := by
  obtain ⟨C,hC,hsel⟩ := moving_low_clock σ p M E
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hsel,eventually_ge_atTop (1:ℝ),scaleQ_tendsto.eventually_ge_atTop 2,
    motion_windows σ p E] with L hsel' hL hQ hwin
  intro f k hf hk
  obtain ⟨U,Y,hy,hv⟩ := hsel' hf hk
  refine ⟨U,Y,hy,?_⟩
  intro s₀ c₀ lam B hc h
  obtain ⟨v,hv'⟩ := hv hc h
  refine ⟨v,?_⟩
  intro N P a i b hp ha hi hb hN S Q ω hI hJ X V
  obtain ⟨he,hs,_⟩ := hwin hf hc h
  have hX := ((clockSchedule h (scaleQ_pos L)).graphSolution_iff σ p k).mp
    (v.fullPath_solves σ p hN)
  have hL₀ := zero_lt_one.trans_le hL
  have hQ₀ : 0 < Q := scaleQ_pos L
  have hw : 0 < ω := by unfold ω amplitude; positivity
  have hgr : 0 ≤ growth f L := by have := hf.pos σ p; unfold growth; positivity
  have hV : 0 ≤ V ∧ V ≤ 2 * (C * linearCost L P k * (1/L^78) * a +
      Q^(30*⌈E⌉₊+200+⌈E⌉₊+b+1) * i) := by
    refine moving_pair σ p hs (he.1.trans he.2) (movingRadius_continuous _ _ _ _).continuousOn
      ((energyWeight_mono (by positivity) hgr _ _).monotoneOn _)
      (hw.trans_le (energyWeight_ge (by positivity) _ _ _ _)) hX.continuousOn ?_
    intro d
    refine ⟨_,low_parts σ p v d hN,?_⟩
    exact (hv' hp ha hi hb (part_integrable σ p d hN)
      (part_bound σ p d hI) (part_bound σ p d hJ)).2
  exact ⟨hV.1,hV.2.trans (double_bound hQ hi (by unfold earlyExp; omega))⟩

/-- The same bound for every high-frequency solution from zero.
It applies to the graph embedded from the compatible vertical jets. -/
theorem moving_high_full (M : ℕ) (E : ℝ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop,
      ∀ {s₀ c₀ f : ℝ} {lam B : ℝ → ℝ},
      Tuned ν q R (scaleMu L) f → c₀ ∈ Ioc (0:ℝ) 1 →
      ∀ h : TimeChange.Evolution s₀ (scaleQ L) (duration c₀ f L) f E lam B,
      ∀ {N X : ℝ → FullGraph ν} {k P a aI ω : ℝ} {b : ℕ},
        P ∈ Icc 1 (L^20) → 0 ≤ a → 0 ≤ aI → 0 < ω →
        7/2 < k → IntervalIntegrable N volume s₀ 0 →
        (clockSchedule h (scaleQ_pos L)).GraphSolution q k N s₀ 0 X →
        let S := duration c₀ f L
        let Q := scaleQ L
        (∀ᵐ r ∂volume.restrict (Icc s₀ (-S)),
          Real.exp (movingRadius f P Q S r * k) * (1 + |k|)^M *
            ‖N r‖ ≤ 2 * ω * aI) →
        (∀ᵐ r ∂volume.restrict (Icc (-S) 0),
          Real.exp (movingRadius f P Q S r * k) * (1 + |k|)^M *
            ‖N r‖ ≤ (1/L^78) * amplitude (1/L^78) (growth f L) r * a) →
        let V := vSup (-(Q^2)) (movingRadius f P Q S) (energyWeight ω (1/L^78) (growth f L) S)
          M k (extendLeft s₀ (pairPath σ p X))
        0 ≤ V ∧ V ≤ C * linearCost L P k * (1/L^78) * a +
          Q^(earlyExp E b) * aI := by
  obtain ⟨C,hC,hsel⟩ := moving_high_clock σ p M E
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hsel,eventually_ge_atTop (1:ℝ),scaleQ_tendsto.eventually_ge_atTop 2,
    motion_windows σ p E] with L hsel' hL hQ hwin
  intro s₀ c₀ f lam B hf hc h N X k P a i ω b hp ha hi hw hk hN hx S Q hI hJ V
  obtain ⟨h₀,hv⟩ := hsel' hf hc h
  obtain ⟨_,hs,_⟩ := hwin hf hc h
  have hX := ((clockSchedule h (scaleQ_pos L)).graphSolution_iff σ p k).mp hx
  have hL₀ := zero_lt_one.trans_le hL
  have hgr : 0 ≤ growth f L := by have := hf.pos σ p; unfold growth; positivity
  have hk₀ : 0 ≤ k := by linarith
  have hV : 0 ≤ V ∧ V ≤ 2 * (C * linearCost L P k * (1/L^78) * a +
      Q^(24+2*⌈E⌉₊) * i) := by
    refine moving_pair σ p hs h₀ (movingRadius_continuous _ _ _ _).continuousOn
      ((energyWeight_mono (by positivity) hgr _ _).monotoneOn _)
      (hw.trans_le (energyWeight_ge (by positivity) _ _ _ _)) hX.continuousOn ?_
    intro d
    refine ⟨_,high_parts σ p d hk₀ h₀ hN hx,?_⟩
    exact (hv hp ha hi hw hk (part_integrable σ p d hN)
      (part_bound σ p d hI) (part_bound σ p d hJ)).2.2
  exact ⟨hV.1,hV.2.trans (double_bound hQ hi (by unfold earlyExp; omega))⟩

end GsqgSingular.WeightedStep
