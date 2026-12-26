module

public import GsqgSingular.PropagatorJets
public import GsqgSingular.PropagatorTracePower
public import GsqgSingular.PropagatorBackward
public import GsqgSingular.PropagatorSelection

@[expose] public section

/-! # Polynomial propagation with integrable forcing

A single bound on the initial jet norm plus integrated forcing and on
the energy norm gives a polynomial bound for the full jet. In the
forward case the bound can be a nondecreasing weight. The time window
is allowed to be strictly smaller than the coefficient domain.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set MeasureTheory Filter Horizontal.VerticalJet
open Hyperplane (Schedule)

variable {ε α a b d e u k Q C I δ A B p : ℝ} {φ : ℝ → ℝ} {M j : ℕ}
    (w : StripProfile α ε φ) {S : Schedule a b d}
    {X F : ℝ → Jet (domain ε) M} {x : Jet (domain ε) M}

private theorem speed_forced (h : w.SpeedEstimate M C) (hC : 0 ≤ C) (hk : 0 ≤ k)
    (hB : 0 ≤ B) (hb : B ≤ A) {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ A)
    (hδ : δ ∈ Ioc 0 1) (hj : j ≤ M) (x f : Jet (domain ε) M)
    (hI : ‖w.embed M x‖ ≤ I) (y : domain ε) :
    jetSpeed j y x (w.generatorCLM M (m*k) B x + f) (w.angular (m*k) B y) ≤
      A*C*δ^(2-α)*k*‖component _ M j x‖ +
        earlyCost α A C δ*k*(I + ∑ i ∈ Finset.range j, ‖component _ M i x‖) + ‖f‖ := by
  have hA := hm.trans hm'
  have hδ' := hδ.1
  have hcost : 0 ≤ earlyCost α A C δ := by unfold earlyCost; positivity
  have hs := w.speed_early h hC hB hδ hk hm hm' hb hj x 0 y
  rw [smul_zero,add_zero,map_zero,norm_zero,zero_add,← w.embed_norm,add_mul,
    mul_right_comm (A*C*δ^(2-α)),mul_right_comm (earlyCost α A C δ)] at hs
  rw [jetSpeed,map_add,add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add
    (hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add hI le_rfl) (mul_nonneg hcost hk)))) ?_)
  exact (ContinuousMap.norm_coe_le_norm (component _ M j f) y).trans
    (norm_component_le _ M j f)

def jetPower (α : ℝ) (M n i : ℕ) := traceExponent α n i * (M+1)

theorem jet_growth (n i : ℕ) (h : w.SpeedEstimate M C) (hC : C ∈ Icc 0 Q)
    (hQ : 4 ≤ Q) (hk : 0 ≤ k) (hp : a ≤ p) (he : e ≤ b)
    (hw : ∀ t ∈ Icc p e, S.lam t ≤ Q^n ∧ S.shear t ≤ Q^n)
    (hlen : k*(e-p) ≤ Q^i)
    (hX : Solves (w.jetField S M k) F p e u x X)
    (hu : u ∈ Icc p e) (hF : IntervalIntegrable F volume p e)
    (hi : ‖x‖ + (∫ t in p..e, ‖F t‖) ≤ I)
    (hE : ∀ t ∈ Icc p e, ‖w.embed M (X t)‖ ≤ I) :
    ∀ t ∈ Icc p e, ‖X t‖ ≤ Q^(jetPower α M n i)*I := by
  let := w.nonempty_domain
  have hq : 0 < Q := by linarith only [hQ]
  have hl := sub_nonneg.mpr (hu.1.trans hu.2)
  have hI := (norm_nonneg _).trans (hE _ hu)
  let δ := traceCutoff α n i Q
  obtain ⟨hδ,hs,hB,hT⟩ := trace_cost n i w.upper hQ
    (show Q^n ∈ Icc 0 (Q^n) from ⟨by positivity,le_rfl⟩) hC
    (show k*(e-p) ∈ Icc 0 (Q^i) from ⟨mul_nonneg hk hl,hlen⟩)
  have hc := hC.1
  have hδ₀ := hδ.1
  have hsmall : Q^n*C*δ^(2-α)*k*(e-p) ≤ 1/2 := by rw [mul_assoc _ k]; exact hs
  have hit := jet_trace_integral hX hu hF hi (mul_nonneg hB hk) (by
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hq.le n) hc)
      (Real.rpow_nonneg hδ₀.le _)) hk)
    hsmall (by
      intro j hj y
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have ht' := Icc_subset_Icc hp he ht
      refine ⟨w.angular (S.lam t*k) (S.shear t) y,?_⟩
      exact w.speed_forced h hc hk (S.shear_nonneg _ ht') (hw t ht).2
        (S.lam_nonneg _ ht') (hw t ht).1 hδ hj (X t) (F t) (hE _ ht) y)
  intro t ht
  refine (hit t ht).trans (mul_le_mul_of_nonneg_right ?_ hI)
  rw [← mul_assoc 2,mul_assoc _ k,jetPower,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hT _

theorem jet_growth_monotone (n i : ℕ) (h : w.SpeedEstimate M C) (hC : C ∈ Icc 0 Q)
    (hQ : 4 ≤ Q) (hk : 0 ≤ k) (hp : a ≤ p) (he : e ≤ b)
    (hw : ∀ t ∈ Icc p e, S.lam t ≤ Q^n ∧ S.shear t ≤ Q^n)
    (hlen : k*(e-p) ≤ Q^i)
    (hX : Solves (w.jetField S M k) F p e p x X)
    (hF : IntervalIntegrable F volume p e)
    {W : ℝ → ℝ} (hW : MonotoneOn W (Icc p e))
    (hi : ∀ t ∈ Icc p e, ‖x‖ + (∫ r in p..t, ‖F r‖) ≤ W t)
    (hE : ∀ t ∈ Icc p e, ‖w.embed M (X t)‖ ≤ W t) :
    ∀ t ∈ Icc p e, ‖X t‖ ≤ Q^(jetPower α M n i)*W t := by
  intro t ht
  have hp' := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hf := hF.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hp') (Icc_subset_uIcc ht))
  have hs : Icc p t ⊆ Icc p e := Icc_subset_Icc_right ht.2
  exact w.jet_growth n i h hC hQ hk hp (ht.2.trans he) (fun _ hr => hw _ (hs hr))
    ((mul_le_mul_of_nonneg_left (sub_le_sub ht.2 le_rfl) hk).trans hlen)
    (hX.restrict hp' ht) (left_mem_Icc.mpr ht.1) hf (hi t ht)
    (fun _ hr => (hE _ (hs hr)).trans (hW (hs hr) ht hr.2)) t (right_mem_Icc.mpr ht.1)

end GsqgSingular.Propagator.StripProfile
