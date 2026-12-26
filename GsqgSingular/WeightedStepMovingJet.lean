/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepFirstJet
public import GsqgSingular.WeightedStepMovingSource
public import GsqgSingular.WeightedStepBudget

@[expose] public section

/-!
# From the moving graph energy to the full weighted vertical bounds

The early analytic cost is paid by the gap between the two exponents.
Only the actual segment contributes to the differential inequalities.
The conclusion covers the entire left extension.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Propagator.StripProfile (jetForcing traceCutoff lateCost)
open Band (density Scales)
open FirstScale (growth duration)

variable {α ε R s L P f k Q S h : ℝ} {φ : ℝ → ℝ} {M b : ℕ}
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

def motionEnergy (L P f Q S h : ℝ) (b M : ℕ) (s k : ℝ)
    (X : ℝ → FullGraph (density φ)) :=
  vSup (-(Q^2)) (movingRadius f P Q S) (movingV L Q h S b) M k
    (extendLeft s (pairPath σ w.bump.profile X))

theorem energy_point {X : ℝ → Jet (domain ε) M} (hX : ContinuousOn X (Icc s 0))
    (hs : -(Q^2) ≤ s) (hQ : 0 < Q) (hL : 0 < L) (hh : 0 ≤ h)
    (P f S : ℝ) (b : ℕ) (k : ℝ) :
    ∀ t ∈ Icc s 0, Real.exp (movingRadius f P Q S t*k) * (1+|k|)^M *
      ‖w.embed M (X t)‖ ≤
      motionEnergy w σ L P f Q S h b M s k (fun r => w.embed M (X r)) * movingV L Q h S b t := by
  have hr : 0 < 1/L^78 := by positivity
  have ht : 0 < earlyWeight L Q h S b := by unfold earlyWeight amplitude; positivity
  intro t ht'
  exact energy_actual w σ hs hX (movingRadius_continuous _ _ _ _).continuousOn
    ((energyWeight_mono hr.le hh _ _).monotoneOn _)
    (ht.trans_le (energyWeight_ge hr.le _ _ _ _)) k ht'

theorem moving_seed_bound {X : ℝ → Jet (domain ε) M} {x : Jet (domain ε) M}
    (hX : ContinuousOn X (Icc s 0)) (hx : X s = x)
    (hs : -(Q^2) ≤ s) (hQ : 0 < Q) (hL : 0 < L) (hh : 0 ≤ h)
    (hf : 0 < f) (hp : 0 < P) (hS : 0 < S) (hi : s < -S) (b : ℕ) (hk : 0 ≤ k) :
    ‖w.embed M x‖ ≤
      motionEnergy w σ L P f Q S h b M s k (fun r => w.embed M (X r)) * earlyWeight L Q h S b := by
  have ht : s ≤ 0 := hi.le.trans (neg_nonpos.mpr hS.le)
  have he := energy_point w σ hX hs hQ hL hh P f S b k s (left_mem_Icc.mpr ht)
  have hρ : 0 ≤ movingRadius f P Q S s := le_trans (by unfold baseRadius; positivity)
    (movingRadius_bounds hf hp hQ hS (hs.trans hi.le) ⟨hs,ht⟩).1
  rw [movingV,energyWeight,ite_eq_left hi] at he
  exact tau_le w (ρ := movingRadius f P Q S) hk hρ hx he

variable [IsProbabilityMeasure (density φ)]

set_option maxHeartbeats 1300000 in
theorem moving_vertical (M : ℕ) (E : ℝ) (d b : ℕ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ {s c₀ f k P : ℝ} {lam B : ℝ → ℝ} {c : ℕ},
      Tuned (density φ) (α-1) R (scaleMu L) f →
      c₀ ∈ Ioc (0:ℝ) 1 → P ∈ Icc 1 (L^20) → 0 < k →
      jetFloor α E M d b ≤ c →
      ∀ hT : TimeChange.Evolution s (scaleQ L) (duration c₀ f L) f E lam B,
      ∀ {N : Course ε M s} {X : ℝ → Jet (domain ε) M} {x : Jet (domain ε) M}
        {a i C₁ : ℝ} {A : ℕ → ℝ},
        MovingSource w L P f (scaleQ L) (duration c₀ f L) (growth f L) b c k a i A N →
        ∀ hX : Propagator.Solves
          (w.jetField (clockSchedule hT (scaleQ_pos L)) M k)
          (jetForcing (clockSchedule hT (scaleQ_pos L)) k (extend N)) s 0 s x X,
        ‖x‖ ≤ scaleQ L^d * ‖w.embed M x‖ → (7/2 < k → x = 0) →
        (let V := motionEnergy w σ L P f (scaleQ L) (duration c₀ f L) (growth f L) b M s k
            (fun r => w.embed M (X r))
         0 ≤ V ∧ V ≤ C₁ * linearCost L P k * (1/L^78) * a + scaleQ L^(earlyExp E b) * i) →
        MovingEstimates w σ L P f (scaleQ L) (duration c₀ f L) (growth f L) b c
          (max C₁ C) (scaleQ L^(earlyExp E b)) k a i A (curve hX.continuousOn) := by
  let _ : Nonempty (domain ε) := w.nonempty_domain
  obtain ⟨C,hC,hspeed⟩ := w.speed_estimate M
  let F := Band.kc (density φ) (α-1) 0
  have hF : 0 < F := Band.kc_pos σ w.bump.profile le_rfl (Band.Bstar_pos σ w.bump.profile)
  let K := slopeCost F C
  have hK : 0 ≤ K := (slopeCost_bound hF hC.le le_rfl).1
  refine ⟨128*K+1,by positivity,?_⟩
  filter_upwards [moving_budget E M d b w.upper hF hC.le, motion_windows σ w.bump.profile E,
    eventually_ge_atTop 1] with L hbudget hwin hL
  intro s c₀ f k P lam B c hf hc hp hk hfloor hT N X x a i C₁ A hN hX hi hz hV
  let S := duration c₀ f L
  let Q := scaleQ L
  let H := growth f L
  let ρ := movingRadius f P Q S
  let v := movingV L Q H S b
  let W := movingJ α L Q H S c
  let V := motionEnergy w σ L P f Q S H b M s k (fun r => w.embed M (X r))
  have hL₀ := zero_lt_one.trans_le hL
  have hf₀ := hf.pos σ w.bump.profile
  have hp₀ := zero_lt_one.trans_le hp.1
  have hQ : 0 < Q := scaleQ_pos L
  have hQ₁ : 1 ≤ Q := scaleQ_ge_one L
  have hH : 0 ≤ H := by unfold H growth; positivity
  have hr : 0 < 1/L^78 := by positivity
  obtain ⟨he,hs,hS,hS',_⟩ := hwin hf hc hT
  have hstart : s < -S := by unfold S; linarith only [hT.start,hS]
  have hlen : S ≤ (3/4*F)⁻¹ * L^41 := hS'.trans_eq (by rw [div_eq_inv_mul])
  have hactual : s ≤ 0 := he.1.trans he.2
  have hcost := (slopeCost_bound hF hC.le hf.lower).2
  obtain ⟨hlarge,hstep,hd,hA₀,hC₀,hsmall,hgap⟩ := hbudget hp hf.lower hfloor
  have hv := energy_point w σ hX.continuousOn hs hQ hL₀ hH P f S b k
  have hin : ‖x‖ ≤ Q^d * earlyWeight L Q H S b * V := by
    have ht := moving_seed_bound w σ hX.continuousOn hX.2.1 hs hQ hL₀ hH hf₀ hp₀ hS
      hstart b hk.le
    refine hi.trans ((mul_le_mul_of_nonneg_left ht (pow_nonneg hQ.le d)).trans_eq ?_)
    change Q^d * (V * earlyWeight L Q H S b) = _
    ring
  have hA := clock_pair_early hT hQ₁ hS
  have hB := clock_pair_late hT hQ₁ hS hf₀ hf.upper
  have hI := hN.2.1
  have hJ := hN.2.2.2
  rw [abs_of_nonneg hk.le] at hI hJ
  let U := clockSchedule hT hQ
  have hearly := w.earlyJetInput U hspeed hC.le hk.le he hd hA
    (fun r hr' => hv r (Icc_subset_Icc_right he.2 hr')) hI
  have hd' : singularCutoff α L ∈ Ioc (0:ℝ) 1 := by
    have hμ : 1/L^40 ≤ 1 :=
      (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hL)).trans_eq one_div_one
    unfold singularCutoff
    exact ⟨by positivity,pow_le_one₀ (by positivity) hμ⟩
  have hlate := w.lateJetInput (S := U) hspeed hC.le hk.le he hd' hB
    (fun r hr' => hv r (Icc_subset_Icc_left he.1 hr')) hJ
  obtain ⟨ha,hi',hg⟩ := hN.1
  have hj := ev_lj_moving hX he hs w.lower w.upper hL hp hk.le hf₀ hf.upper hQ
    hS hlen hH hr (one_le_pow₀ hQ₁) (one_le_pow₀ hQ₁) hstep
    hV.1 hi' hg (pow_nonneg hQ.le d) hA₀ hC₀ hsmall hin hz hgap hK hlarge
    (StripProfile.lateCost_nonneg (by positivity : 0 ≤ F+1) hC.le) hcost hearly hlate
  change LinearEstimates M L P S (max C₁ (128*K+1)) (Q^(earlyExp E b)) k a i
    (graphEnergy (energyMap w σ M) ρ v k (common (-(Q^2)) (curve hX.continuousOn))) A
    (graphJets ρ W k (common (-(Q^2)) (curve hX.continuousOn)))
  rw [energy_common w σ _ hactual hX.continuousOn ρ v hk.le,
    jets_common _ hactual hX.continuousOn ρ W hk.le]
  refine ⟨⟨ha,hi',hg⟩,⟨hV.1,fun j hj' => (hj j hj').1⟩,?_,?_⟩
  · refine hV.2.trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (zero_le_one.trans (linearCost_one hL hp.1 k))) hr.le) ha
  · intro j hj'
    refine (hj j hj').2.trans (add_le_add (add_le_add le_rfl ?_) ?_)
    · have hm : 128*K ≤ max C₁ (128*K+1) :=
        (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hp₀.le) hS.le) hr.le)
          (hg j hj')
    · have hμ : 1/L^40 ≤ 1 :=
        (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hL)).trans_eq one_div_one
      have hpow : 1 ≤ Q^(earlyExp E b) := one_le_pow₀ hQ₁
      exact mul_le_mul_of_nonneg_right (le_trans (by linarith only [hμ]) hpow) hi'

end GsqgSingular.WeightedStep
