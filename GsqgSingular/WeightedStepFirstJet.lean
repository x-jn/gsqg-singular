/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepTrace
public import GsqgSingular.WeightedStepResponse
public import GsqgSingular.PropagatorJets

@[expose] public section

/-!
# The first strip, energy and vertical jets together

The two estimates use the same solution of the physical graph equation.
All constants are chosen before the potential and the horizontal mode.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Propagator.StripProfile (jetForcing lateCost)
open Band (density Scales)
open scoped Real

variable {α ε R a L P f k : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem jets_curve {X : ℝ → Jet (domain ε) M} (hX : ContinuousOn X (Icc a 0))
    (ρ : ℝ → ℝ) (W : ℕ → ℝ → ℝ) (hk : 0 ≤ k) :
    graphJets ρ W k (curve hX) = verticalSup a a ρ W k X := by
  have hc : ContinuousOn (extendLeft a X) (Icc a 0) := extendLeft_continuousOn hX
  have he : curve hc = curve hX := by
    refine ContinuousMap.ext fun r => ?_
    rw [curve_apply,curve_apply,extendLeft,max_eq_right r.property.1]
  rw [← he]
  funext j
  have h := graphJets_eq hc ρ W k j
  change graphJets ρ W k (curve hc) j = _ at h
  rw [abs_of_nonneg hk] at h
  exact h

theorem energy_curve {X : ℝ → Jet (domain ε) M} (hX : ContinuousOn X (Icc a 0))
    (ρ v : ℝ → ℝ) (hk : 0 ≤ k) :
    graphEnergy (energyMap w σ M) ρ v k (curve hX) =
      vSup a ρ v M k (pairPath σ w.bump.profile (fun t => w.embed M (X t))) := by
  have h := graphEnergy_eq (energyMap w σ M) hX ρ v k
  rw [abs_of_nonneg hk] at h
  exact h

theorem embed_integrable (ha : a ≤ 0) (N : Course ε M a) :
    IntervalIntegrable (fun r => w.embed M (extend N r)) volume a 0 :=
  ((w.embed M).continuous.comp_continuousOn (extend_continuousOn N)).intervalIntegrable_of_Icc ha

abbrev FirstEstimates (L P f C k : ℝ) (N X : Course ε M (-(L^40))) : Prop :=
  let ρ := firstRadius f P (L^40)
  let E := graphEnergy (u := -(L^40)) (energyMap w σ M) ρ (fun _ => 1/L^78) k
  let J := graphJets (M := M) (E := domain ε) (u := -(L^40)) ρ
    (firstJetWeight (jetRatio α L) (1/L^78)) k
  LinearEstimates M L P (L^40) C 0 k (L^78 * E N) 0 (E X) (fun j => L^78 * J N j) (J X)

theorem tau_le {X : ℝ → Jet (domain ε) M} {x : Jet (domain ε) M}
    {ρ : ℝ → ℝ} {r₀ V : ℝ}
    (hk : 0 ≤ k) (hρ : 0 ≤ ρ a) (hx : X a = x)
    (he : Real.exp (ρ a*k) * (1+|k|)^M * ‖w.embed M (X a)‖ ≤ V * r₀) :
    ‖w.embed M x‖ ≤ V * r₀ := by
  rw [hx] at he
  refine le_trans ?_ he
  apply le_mul_of_one_le_left (norm_nonneg _)
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg hρ hk))
    (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))

set_option maxHeartbeats 800000 in
theorem first_at_scale
    {F C K K₀ C₁ : ℝ}
    {N : Course ε M (-(L^40))} {X : ℝ → Jet (domain ε) M} {x : Jet (domain ε) M}
    (hL : 1 ≤ L) (hp : P ∈ Icc 1 (L^20)) (hf : 0 < f) (hF : f ≤ F) (hk : 0 < k)
    (hC : 0 ≤ C) (hspeed : w.SpeedEstimate M C)
    (hK : 0 ≤ K) (hcost : lateCost F C ≤ K * f) (hlarge : 4*(32*K) ≤ L)
    (hK₀ : 0 ≤ K₀) (hgap : 4 * (lowFactor M F * K₀) ≤ L)
    (hi : ‖x‖ ≤ K₀ * ‖w.embed M x‖) (hz : 7/2 < k → x = 0)
    (hX : Propagator.Solves
      (w.jetField (Schedule.frozen (-(L^40)) 0 f 0 hf.le le_rfl) M k)
      (jetForcing (Schedule.frozen (-(L^40)) 0 f 0 hf.le le_rfl) k (extend N))
      (-(L^40)) 0 (-(L^40)) x X)
    (hV : let b := L^78 * graphEnergy (energyMap w σ M) (firstRadius f P (L^40))
            (fun _ => 1/L^78) k N
          let V := vSup (-(L^40)) (firstRadius f P (L^40)) (fun _ => 1/L^78)
            M k (pairPath σ w.bump.profile (fun r => w.embed M (X r)))
          0 ≤ V ∧ V ≤ C₁ * linearCost L P k * (1/L^78) * b) :
    FirstEstimates w σ L P f (max C₁ (64*K)) k N (curve hX.continuousOn) := by
  let _ : Nonempty (domain ε) := w.nonempty_domain
  let ρ := firstRadius f P (L^40)
  let v := fun _ : ℝ => 1/L^78
  let W := firstJetWeight (jetRatio α L) (1/L^78)
  let S := Schedule.frozen (-(L^40)) 0 f 0 hf.le le_rfl
  let V := vSup (-(L^40)) ρ v M k (pairPath σ w.bump.profile (fun r => w.embed M (X r)))
  let b := L^78 * graphEnergy (energyMap w σ M) ρ v k N
  let g := fun j => L^78 * graphJets ρ W k N j
  have hL₀ := zero_lt_one.trans_le hL
  have ht : -(L^40) ∈ Icc (-(L^40)) 0 := left_mem_Icc.mpr (neg_nonpos.mpr (by positivity))
  have hρ : ContinuousOn ρ (Icc (-(L^40)) 0) := (firstRadius_continuous _ _ _).continuousOn
  have hr : 0 < 1/L^78 := by positivity
  have hp₀ := zero_lt_one.trans_le hp.1
  have hρ₀ : 0 ≤ ρ (-(L^40)) :=
    le_trans (by unfold baseRadius; positivity)
      (firstRadius_bounds hf hp₀ (by positivity) ht).1
  have hVt (r : ℝ) (hr' : r ∈ Icc (-(L^40)) 0) :
      Real.exp (ρ r*k) * (1+|k|)^M * ‖w.embed M (X r)‖ ≤ V * v r :=
    energy_at σ w.bump.profile hr' hρ (v := v) (fun _ _ _ _ _ => le_rfl) hr
      ((w.embed M).continuous.comp_continuousOn hX.continuousOn) M k
  have hi' : ‖x‖ ≤ K₀ * (1/L^78) * V := by
    refine hi.trans ((mul_le_mul_of_nonneg_left
      (tau_le w (ρ := ρ) hk.le hρ₀ hX.2.1 (hVt _ ht)) hK₀).trans_eq ?_)
    unfold v
    ring
  obtain ⟨hg,hsrc⟩ := first_jet_source (α := α) hL hk.le ρ hρ N
  have hb : 0 ≤ b := (first_energy_source (energyMap w σ M) hL₀ hk.le ρ hρ N).1
  have hd : singularCutoff α L ∈ Ioc (0:ℝ) 1 := by
    have hμ : 1/L^40 ≤ 1 :=
      (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hL)).trans_eq one_div_one
    unfold singularCutoff
    exact ⟨by positivity,pow_le_one₀ (by positivity) hμ⟩
  have hA : ∀ r ∈ Icc (-(L^40)) 0, S.lam r ≤ F ∧ S.shear r ≤ F :=
    fun _ _ => ⟨hF,(hf.trans_le hF).le⟩
  have hin := w.lateJetInput hspeed hC hk.le ht hd hA hVt hsrc
  have hj := ev_lj_first hX w.lower w.upper hL hp hk.le hf hF hK hlarge
    (StripProfile.lateCost_nonneg (hf.trans_le hF).le hC) hcost hr hV.1 hg hK₀ hgap hi' hz hin
  change LinearEstimates M L P (L^40) (max C₁ (64*K)) 0 k b 0
    (graphEnergy (energyMap w σ M) ρ v k (curve hX.continuousOn)) g
    (graphJets ρ W k (curve hX.continuousOn))
  rw [energy_curve w σ hX.continuousOn ρ v hk.le,jets_curve hX.continuousOn ρ W hk.le]
  refine ⟨⟨hb,le_rfl,hg⟩,⟨hV.1,fun j jM => (hj j jM).1⟩,?_,?_⟩
  · rw [mul_zero,add_zero]
    refine hV.2.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (zero_le_one.trans (linearCost_one hL hp.1 k))) hr.le) hb
  · intro j jM
    rw [mul_zero,add_zero]
    refine (hj j jM).2.trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ _) hp₀.le) (by positivity)) hr.le) (hg j jM)

variable [IsProbabilityMeasure (density φ)]

theorem first_time (L : ℝ) : -(L^40) ≤ 0 := by
  rw [neg_nonpos,show 40 = 20*2 from rfl,pow_mul]
  exact sq_nonneg _

set_option maxHeartbeats 900000 in
/-- Positive frequencies, with the selected initial graph left explicit.
This equation also describes the linear map on differences. -/
theorem first_positive (M : ℕ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ {P f : ℝ}, P ∈ Icc 1 (L^20) →
      ∀ hf : Tuned (density φ) (α-1) R (1/L^40) f,
      ∀ {k : ℝ}, 0 < k →
      ∀ {U : Graph (density φ) →L[ℝ] Graph (density φ)} {Y : Graph (density φ)},
        Choice (density φ) (α-1) (f*k) (f*(1/L^40)) U Y →
      ∀ N : Course ε M (-(L^40)),
      ∃ X : Course ε M (-(L^40)),
        FirstEstimates w σ L P f C k N X ∧
        IsResponse w (Schedule.frozen (-(L^40)) 0 f 0 (hf.pos σ w.bump.profile).le le_rfl)
          k N X ∧
        w.embed M (extend X (-(L^40))) = firstSeed σ w.bump.profile f k U
          (embed_integrable w (first_time L) N) := by
  obtain ⟨C₁,hC₁,henergy⟩ := firstSeed_full σ w.bump.profile M
  obtain ⟨K₀,hK₀,htrace⟩ := first_lift w σ M
  obtain ⟨C,hC,hspeed⟩ := w.speed_estimate M
  let F := Band.kc (density φ) (α-1) 0
  have hF : 0 < F := Band.kc_pos σ w.bump.profile le_rfl (Band.Bstar_pos σ w.bump.profile)
  let K := lateCost F C / (3/4*F)
  have hD := StripProfile.lateCost_nonneg hF.le hC.le
  have hK : 0 ≤ K := div_nonneg hD (by positivity)
  refine ⟨max C₁ (64*K),hC₁.trans_le (le_max_left _ _),?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop F,
    eventually_ge_atTop (4*(32*K)),eventually_ge_atTop (4*(lowFactor M F*K₀))]
    with L hL hm hlarge hgap
  intro P f hp hf k hk U Y hU N
  have hf₀ := hf.pos σ w.bump.profile
  have hL₀ := zero_lt_one.trans_le hL
  have ht := first_time L
  have hN := embed_integrable w ht N
  have hcost : lateCost F C ≤ K*f := by
    calc
      _ = K * (3/4*F) := (div_mul_cancel₀ _ (by positivity : 3/4*F ≠ 0)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hf.lower hK
  obtain ⟨x,hx,hi⟩ := htrace ht (mul_pos hf₀ hk) hU hN
  have hz (h : 7/2 < k) : x = 0 := by
    apply w.embed_injective M
    rw [hx,firstSeed_high σ w.bump.profile h hN,map_zero]
  let S := Schedule.frozen (-(L^40)) 0 f 0 hf₀.le le_rfl
  obtain ⟨X,hX,hG,_⟩ := w.jet_ivp σ S hk.le (extend_integrable ht N) (left_mem_Icc.mpr ht) x
  rw [hx] at hG
  obtain ⟨hb,hsrc⟩ := first_energy_source (energyMap w σ M) hL₀ hk.le (firstRadius f P (L^40))
    (firstRadius_continuous _ _ _).continuousOn N
  simp only [sqrt_energyMap] at hsrc
  have hV := henergy hL hm hp hb hf hk hU hN hG hsrc
  obtain ⟨he,hin⟩ := response_curve w S ht hX
  refine ⟨_,first_at_scale w σ hL hp hf₀ hf.upper hk hC.le hspeed hK hcost hlarge
    (zero_le_one.trans hK₀) hgap hi hz hX hV,he,?_⟩
  rw [hin,hx]

end GsqgSingular.WeightedStep
