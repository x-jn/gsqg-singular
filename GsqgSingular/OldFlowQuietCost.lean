/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowAbsent
public import GsqgSingular.OldFlowTaylorSpeed
public import GsqgSingular.RecoveryEnergyCosts

@[expose] public section

/-!
# Costs of a bounded-stretch prefix

The transverse radius can grow at a subexponential rate in the exponent
defining the initial width. The loss of a square of the radius in the
velocity estimate is therefore harmless on these prefixes.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter SmoothStability TorusFlow Scales FrameChain FiniteHistory MovingFrame
open TrialUpdate (Domain)
open TrialChoice (Observation)
open RecoveryEnergy.Geometry (localWidth localCut localZone cutoff_one tiny)
open Causal.Observed (matrix speed)
open scoped Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {α b first c C A V S τ B Λ : ℝ} {K : ℕ → ℝ}
    {N n i : ℕ} {x : Domain α b first c C K} {y : ℕ → Stage b}

theorem zone_subexponential (hb : 0 < b) (α : ℝ) :
    Subexponential b (9/10) (localZone α b) := by
  have hw : Subexponential b (9/10) (localWidth α b) := by
    change Subexponential b (9/10) (fun i => Real.exp (α/100 * Real.sqrt (L b i)))
    simpa only [Real.sqrt_eq_rpow] using
      (Subexponential.exp_power hb (by norm_num : (1/2:ℝ) < 9/10) (α/100))
  exact (hw.rpow (1-(α-1)/20)).rpow (3/4)

theorem zone_cost (hb : 0 < b) (α V E A M : ℝ) :
    ∀ᶠ i : ℕ in atTop,
    4*V ≤ Q b (i+1)^4 ∧ 2*E*w b i*localZone α b i ≤ 1 ∧
      (2*M*E)*w b i + (8*A*E)*(w b i*(localZone α b i)^2) ≤ tiny b i := by
  have hε : 0 < (9/10:ℝ) := by norm_num
  have hzone := zone_subexponential hb α
  have hq := (Subexponential.scale_Q hb hε 1).pow 2
  have hz (f : ℕ → ℝ) (h : Subexponential b (9/10) f) :
      Tendsto (fun i => f i * w b i) atTop (𝓝 0) := by
    simpa only [w,neg_one_mul] using (h.summable hb hε zero_lt_one).tendsto_atTop_zero
  have h₁ := (hz _ hzone).const_mul (2*E)
  have h₂ := ((hz _ hq).const_mul (2*M*E)).add
    ((hz _ (hq.mul (hzone.pow 2))).const_mul (8*A*E))
  rw [mul_zero] at h₁
  rw [mul_zero,mul_zero,zero_add] at h₂
  filter_upwards [(tendsto_Q hb).eventually_ge_atTop (4*V),
    h₁.eventually (gt_mem_nhds zero_lt_one),h₂.eventually (gt_mem_nhds zero_lt_one)] with i hi hi₁ hi₂
  refine ⟨hi.trans (((Q_strictMono hb).monotone (Nat.le_succ i)).trans
    (le_self_pow₀ (one_le_Q _ _) (by decide))),?_,?_⟩
  · exact le_trans (le_of_eq (show 2*E*w b i*localZone α b i =
      2*E*(localZone α b i*w b i) by ring)) hi₁.le
  · rw [tiny,← one_div,le_div_iff₀ (pow_pos (Q_pos _ _) _)]
    refine le_trans ?_ hi₂.le
    exact le_of_eq (by ring)

theorem Quiet.delta (h : Quiet b τ V S N n y) (hV : 0 < V) (hs : S ≤ T b)
    (hi : i ≤ n) {t : ℝ} (ht : t ∈ Icc 0 S) :
    let E := Real.exp (2*V*T b)
    let δ := (y i).F.δ (w b i) t
    δ ≤ E*w b i ∧ w b i ≤ E*δ := by
  obtain ⟨hl,hu⟩ := (h.1 i hi t ht).2.1
  have hp := (Real.exp_pos _).trans_le hl
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hs)
    (by positivity : 0 ≤ 2*V))
  have hh : ((y i).F.g t)⁻¹ ≤ Real.exp (2*V*T b) := by
    refine ((inv_le_inv₀ hp (Real.exp_pos _)).mpr hl).trans ?_
    rw [← Real.exp_neg,neg_neg]
    exact he
  constructor
  · rw [Frame.δ,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right hh (w_pos _ _).le
  · rw [Frame.δ,← mul_div_assoc,le_div_iff₀ hp,mul_comm (w b i)]
    exact mul_le_mul_of_nonneg_right (hu.trans he) (w_pos _ _).le

set_option maxHeartbeats 900000 in
theorem Survives.residual (h : Survives α b first c C K)
    (ha : 1 < α) (hu : α < 2) (hb : 0 < b) (hf : 0 < first) (hc : 0 < c)
    (hV : 0 < V) :
    ∀ᶠ i : ℕ in atTop, ∀ {B S Λ τ : ℝ} {N n : ℕ}
      {x : Domain α b first c C K} {y : ℕ → Stage b},
      i ≤ n → S ≤ T b → Quiet b τ V S N n y → Observation ha hu B S Λ n x y →
      ∀ t ∈ Icc 0 S,
      |shear ((y i).M t) ((y i).F.e t)| ≤ Q b (i+1)^4 ∧
      ∀ z : Point, ‖z‖ ≤ localZone α b i →
        ‖(y i).F.residual (w b i) (Clock.physicalVelocity ha hu.le B (datum n x)) t z‖ ≤
          tiny b i := by
  obtain ⟨A,hA,ho⟩ := h.taylor ha hu hb hf hc
  obtain ⟨M,hM,hy⟩ := h.younger ha hu.le hb hf hc 2
  let E := Real.exp (2*V*T b)
  filter_upwards [hy,zone_cost hb α V E A M] with i hi hi'
  intro B S Λ τ N n x y hin hs hq hobs t ht
  have ht' := Icc_subset_Icc_right hs ht
  have he := (y i).F.unit _ ht'
  have hd := hq.delta hV hs hin ht
  have hr := (zone_subexponential hb α).1 i
  refine ⟨(Stretch.shear_opNorm _ he).trans ((mul_le_mul_of_nonneg_left
    (hq.1 i hin t ht).1 (by norm_num : (0:ℝ) ≤ 4)).trans hi'.1),?_⟩
  intro z hz
  rw [← OldField.scaled_frame,(hobs.2 i hin).1 ht]
  exact (residual_control ((y i).F.δ_pos (w_pos b i) ht') (w_pos b i) hr.le he
    hA.le hM.le hd.1 hd.2 hi'.2.1 (ho B n x i t ht') (hi B n x hin t ht') z hz).trans hi'.2.2

end GsqgSingular.OldFlow
end
