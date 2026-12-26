module

public import GsqgSingular.PropagatorJets
public import GsqgSingular.PropagatorFlat
public import GsqgSingular.PropagatorBackward

@[expose] public section

/-! # Recovering a selected trace from its homogeneous normal

Lift the backward trajectory at the switching time. A polynomial energy
bound at intermediate times propagates to the Banach norm with a finite
loss, without the exponential cost of the full Banach propagator.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set Filter MeasureTheory Horizontal.VerticalJet
open Band (Scales both density)
open Hyperplane (FullGraph Schedule)

variable {α ε a b u d k A C D K R δ : ℝ} {φ : ℝ → ℝ}
    {M : ℕ} (w : StripProfile α ε φ) (S : Schedule a b d)

theorem backward_bound (h : w.SpeedEstimate M C) (hC : 0 ≤ C) (hk : 0 ≤ k)
    (hab : a ≤ b) (hA : 0 ≤ A) (hw : ∀ r ∈ Icc a b, S.lam r ≤ A ∧ S.shear r ≤ A)
    (hδ : δ ∈ Ioc 0 1) (hsmall : A*C*δ^(2-α)*k*(b-a) ≤ 1/2)
    {X : ℝ → Jet (domain ε) M} {y : Jet (domain ε) M}
    (hX : Solves (w.jetField S M k) (jetForcing S k 0) a b b y X)
    (hK : 1 ≤ K) (hy : ‖y‖ ≤ K*‖w.embed M y‖) (hD : 0 ≤ D)
    (he : ∀ r ∈ Icc a b, ‖w.embed M (X r)‖ ≤ D*‖w.embed M (X a)‖) :
    ‖X a‖ ≤ (3 + 2*(earlyCost α A C δ*k)*(b-a))^(M+1)*K*D*‖w.embed M (X a)‖ := by
  let := w.nonempty_domain
  let I := K*(D*‖w.embed M (X a)‖)
  have hK₀ := zero_le_one.trans hK
  have hδ' := hδ.1
  have hcost : 0 ≤ earlyCost α A C δ := by unfold earlyCost; positivity
  have hi : ‖y‖ ≤ I := by
    have h' := he b (right_mem_Icc.mpr hab)
    rw [hX.2.1] at h'
    exact hy.trans (mul_le_mul_of_nonneg_left h' hK₀)
  have hl (r : ℝ) (hr : r ∈ Icc a b) :
      GraphKernel.tau (signedProfile φ) (Horizontal.value 0 (X r)) ≤ I := by
    rw [← w.embed_norm]
    exact (he _ hr).trans (le_mul_of_one_le_left (by positivity) hK)
  refine (jet_trace hX (right_mem_Icc.mpr hab) hi
    (mul_nonneg hcost hk) (by positivity) hsmall ?_ a (left_mem_Icc.mpr hab)).trans_eq ?_
  · intro j hj z
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    refine ⟨w.angular (S.lam r*k) (S.shear r) z,?_⟩
    have hs := w.speed_early h hC (S.shear_nonneg r hr) hδ hk (S.lam_nonneg r hr)
      (hw r hr).1 (hw r hr).2 hj (X r) 0 z
    rw [map_zero,norm_zero,zero_add] at hs
    refine hs.trans ?_
    rw [add_mul,mul_right_comm (A*C*δ^(2-α)),mul_right_comm (earlyCost α A C δ)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (hl r hr) le_rfl) (mul_nonneg hcost hk))
  · unfold I
    ring

variable [IsProbabilityMeasure (density φ)] (σ : Scales (α-1) R ε)

include σ in
theorem normal_trace (h : w.SpeedEstimate M C) (hC : 0 ≤ C) (hk : 0 ≤ k)
    (hab : a ≤ b) (hA : 0 ≤ A) (hw : ∀ r ∈ Icc a b, S.lam r ≤ A ∧ S.shear r ≤ A)
    (hδ : δ ∈ Ioc 0 1) (hsmall : A*C*δ^(2-α)*k*(b-a) ≤ 1/2)
    {Y : ℝ → FullGraph (density φ)} {y : Jet (domain ε) M}
    (hY : S.GraphSolution (α-1) k 0 b (w.embed M y) Y)
    (hK : 1 ≤ K) (hy : ‖y‖ ≤ K*‖w.embed M y‖) (hD : 0 ≤ D)
    (he : ∀ r ∈ Icc a b, ‖Y r‖ ≤ D*‖Y a‖)
    (Z : FullGraph (density φ)) (c : ℂ)
    (hz : ∀ᵐ z ∂both (density φ), Z z = c*(orientation z*Y a z)) :
    ∃ x : Jet (domain ε) M, w.embed M x = Z ∧
      ‖x‖ ≤ (3 + 2*(earlyCost α A C δ*k)*(b-a))^(M+1)*K*D*‖Z‖ := by
  have hi : IntervalIntegrable (0 : ℝ → Jet (domain ε) M) volume a b := intervalIntegrable_const
  obtain ⟨X,hX,_,hu⟩ := w.jet_ivp σ S hk hi (right_mem_Icc.mpr hab) y
  have hz₀ : (fun _ : ℝ => w.embed M (0 : Jet (domain ε) M)) = 0 := by
    funext r
    exact map_zero _
  have heq : ∀ r ∈ Icc a b, w.embed M (X r) = Y r :=
    fun _ hr => hu Y (by simp only [Pi.zero_apply,hz₀]; exact hY) hr
  have ha := heq a (left_mem_Icc.mpr hab)
  have hb := w.backward_bound S h hC hk hab hA hw hδ hsmall hX hK hy hD
    (fun r hr => by rw [ha,heq r hr]; exact he _ hr)
  have hx : w.embed M (c • w.flat M (X a)) = Z := by
    rw [map_smul]
    apply Lp.ext
    filter_upwards [hz,w.embed_flat_ae (X a),Lp.coeFn_smul c (w.embed M (w.flat M (X a)))]
      with z he' hf hs
    rw [hs,Pi.smul_apply,smul_eq_mul,hf,ha,he']
  refine ⟨_,hx,?_⟩
  rw [← hx,map_smul,norm_smul,norm_smul,w.flat_norm,w.embed_flat_norm]
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg c)).trans_eq (by ring)

end GsqgSingular.Propagator.StripProfile
