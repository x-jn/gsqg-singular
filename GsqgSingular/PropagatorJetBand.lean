module

public import GsqgSingular.PropagatorVertical
public import GsqgSingular.PropagatorJetScale

@[expose] public section

/-! # The vertical estimate on a band at the prescribed singular scales

The pointwise derivative residual contains the graph cutoff bound. The
three other input rows are the energy bound and the source allowances
of ev:source. All time integration, supremum bounds and smallness at
the prescribed total order are then consequences.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Horizontal.VerticalJet Set MeasureTheory

variable {E : Set ℝ} [CompactSpace E] {M : ℕ}
    {A : ℝ → Jet E M →L[ℝ] Jet E M} {X F N : ℝ → Jet E M} {x : Jet E M}
    {a s u k m C K U I V Z P S f f₀ r₀ L α : ℝ} {τ ρ v : ℝ → ℝ}
    {g : ℕ → ℝ} {w : ℕ → ℝ → ℝ}

structure LateJetInput (A : ℝ → Jet E M →L[ℝ] Jet E M) (F X N : ℝ → Jet E M)
    (τ ρ v : ℝ → ℝ) (w : ℕ → ℝ → ℝ) (g : ℕ → ℝ) (s k r₀ C V β δ : ℝ) : Prop where
  nonneg : ∀ r ∈ Icc s 0, 0 ≤ τ r
  energy : ∀ r ∈ Icc s 0, Real.exp (ρ r*k) * (1+|k|)^M * τ r ≤ V * v r
  source : ∀ j ≤ M, ∀ᵐ r ∂volume.restrict (Icc s 0),
    Real.exp (ρ r*k) * horizontal M k j * jetNorm N j r ≤ r₀ * w j r * g j
  residual : ∀ j ≤ M, ∀ y : E, ∀ᵐ r ∂volume.restrict (Icc s 0), ∃ ω : ℝ,
    jetSpeed j y (X r) (A r (X r) + F r) ω ≤ (C * δ^β * jetNorm X j r +
      C * (jetNorm N j r + δ^(β-1) * (τ r + ∑ i ∈ Finset.range j, jetNorm X i r))) * k

theorem late_at_scale [Nonempty E]
    (hX : Solves A F a 0 a x X) (hu : u ≤ a) (hs : s ∈ Icc a 0)
    (ha : 1 < α) (ha' : α < 2) (hL : 1 ≤ L) (hp : P ∈ Icc 1 (L^20))
    (hS : 0 < S) (hS' : S ≤ U * L^41) (hk : 0 ≤ k) (hm : 0 < m)
    (hK : 0 ≤ K) (hlarge : 4*(K*U) ≤ L) (hC : 0 ≤ C) (hr : 0 < r₀)
    (hcost : C * (1/m) ≤ K * P * S)
    (hV : 0 ≤ V) (hZ : 0 ≤ Z) (hg : ∀ j ≤ M, 0 ≤ g j)
    (hw : ∀ j ≤ M, MonotoneOn (w j) (Icc u 0)) (hw₀ : ∀ j ≤ M, ∀ r ∈ Icc u 0, 0 < w j r)
    (hc : ContinuousOn ρ (Icc u 0))
    (hρ : ∀ t ∈ Icc s 0, ∀ r ∈ Icc s t, m * (t-r) ≤ ρ r - ρ t)
    (hvr : ∀ j ≤ M, ∀ r ∈ Icc s 0, v r ≤ jetRatio α L * w j r)
    (hwr : ∀ j ≤ M, ∀ i < j, ∀ r ∈ Icc s 0, w i r ≤ jetRatio α L * w j r)
    (hi : ∀ j ≤ M, ∀ r ∈ Icc u s, Real.exp (ρ r*k) * horizontal M k j *
      jetNorm X j (max a r) ≤ ((1/L^40)/4 * V + Z) * w j r)
    (h : LateJetInput A F X N τ ρ v w g s k r₀ C V (2-α) (singularCutoff α L)) :
    let J := verticalSup u a ρ w k X
    ∀ j ≤ M, 0 ≤ J j ∧ J j ≤ (1/L^40) * (V + ∑ i ∈ Finset.range j, J i) +
      2*K*P*S*r₀*g j + 2*Z := by
  intro J j hj
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨hδ,_,hη,hsmall⟩ := jet_scale_small ha ha' hL hK hlarge hp hS hS' (by positivity : 0 ≤ C * (1/m)) hcost
  have hη₀ := (jetRatio_bounds hL α).1
  obtain ⟨h₀,h₁⟩ := vertical_late hX hu hs hk hm hC hr.le hδ (by positivity : 0 ≤ 1/L^40)
    ⟨hη₀.le,hη.le⟩ hV hZ hg hw hw₀ hc hρ h.nonneg h.energy hvr hwr hi hsmall
    h.source h.residual j hj
  refine ⟨h₀,h₁.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost
    (by norm_num : (0:ℝ) ≤ 2)) (mul_nonneg hr.le (hg j hj))).trans_eq (by ring)

/-- First periodic strip. The only trace assumptions are a bound on
the unweighted initial graph and its vanishing above the cutoff. -/
theorem ev_lj_first [Nonempty E] {K₀ : ℝ}
    (hX : Solves A F (-(L^40)) 0 (-(L^40)) x X)
    (ha : 1 < α) (ha' : α < 2) (hL : 1 ≤ L) (hp : P ∈ Icc 1 (L^20))
    (hk : 0 ≤ k) (hf : 0 < f) (hf₀ : f ≤ f₀) (hK : 0 ≤ K) (hlarge : 4*(32*K) ≤ L)
    (hC : 0 ≤ C) (hcost : C ≤ K * f) (hr : 0 < r₀)
    (hV : 0 ≤ V) (hg : ∀ j ≤ M, 0 ≤ g j)
    (hK₀ : 0 ≤ K₀) (hgap : 4 * (lowFactor M f₀ * K₀) ≤ L)
    (hi : ‖x‖ ≤ K₀ * r₀ * V) (hz : 7/2 < k → x = 0)
    (h : LateJetInput A F X N τ (firstRadius f P (L^40)) (fun _ => r₀)
      (firstJetWeight (jetRatio α L) r₀) g (-(L^40)) k r₀ C V (2-α) (singularCutoff α L)) :
    let J := verticalSup (-(L^40)) (-(L^40)) (firstRadius f P (L^40))
      (firstJetWeight (jetRatio α L) r₀) k X
    ∀ j ≤ M, 0 ≤ J j ∧ J j ≤ (1/L^40) * (V + ∑ i ∈ Finset.range j, J i) +
      64*K*P*L^40*r₀*g j := by
  have hL₀ := zero_lt_one.trans_le hL
  have hT := pow_pos hL₀ 40
  have ht := left_mem_Icc.mpr (neg_nonpos.mpr hT.le)
  have hp₀ := zero_lt_one.trans_le hp.1
  have hlen : L^40 ≤ 1 * L^41 := by
    rw [one_mul]
    exact pow_le_pow_right₀ hL (by decide)
  obtain ⟨hη,hη'⟩ := jetRatio_bounds hL α
  have hratio j t := firstJetWeight_ratios hη hη' hr.le j t
  have hgap' := first_jet_gap hL (mul_nonneg (lowFactor_nonneg M f₀) hK₀) hgap
    (singularOrder_two ha')
  have hρ := (firstRadius_bounds hf hp₀ hT ht).2
  have hinit (j : ℕ) (_ : j ≤ M) :
      ∀ r ∈ Icc (-(L^40)) (-(L^40)), Real.exp (firstRadius f P (L^40) r*k) *
        horizontal M k j * jetNorm X j (max (-(L^40)) r) ≤ ((1/L^40)/4 * V + 0) *
          firstJetWeight (jetRatio α L) r₀ j r := by
    have htrace : jetNorm X j (-(L^40)) ≤ K₀ * r₀ * V := by
      rw [jetNorm,hX.2.1]
      exact (norm_component_le E M j x).trans hi
    have hzero (hk' : 7/2 < k) : jetNorm X j (-(L^40)) = 0 := by
      rw [jetNorm,hX.2.1,hz hk',map_zero,norm_zero]
    have hw := weighted_trace M j hf hf₀ hp.1 hk hρ (jetNorm_nonneg X j _) htrace hzero
    refine first_jet_initial (ρ := firstRadius f P (L^40)) (k := k) (M := M)
      (J := jetNorm X j) (j := j) hr (by positivity : 0 ≤ 1/L^40) hη hη' hV le_rfl hgap'
      (hw.trans_eq ?_)
    ring
  intro J j hj
  obtain ⟨h₀,h₁⟩ := late_at_scale hX le_rfl ht ha ha' hL hp hT hlen hk
    (firstRate_pos hf hp₀ hT) (by positivity : 0 ≤ 32*K) (by simpa only [mul_one] using hlarge)
    hC hr (first_slope_cost hf hp₀ hT hcost) hV (le_rfl : (0:ℝ) ≤ 0) hg
    (fun _ _ _ _ _ _ _ => le_rfl) (fun j _ r _ => firstJetWeight_pos hη hr j r)
    (firstRadius_continuous f P (L^40)).continuousOn
    (fun _ _ _ _ => (firstRadius_diff f P (L^40) _ _).ge)
    (fun j _ r _ => (hratio j r).1) (fun j _ i hij r _ => (hratio j r).2 i hij)
    hinit h j hj
  exact ⟨h₀,h₁.trans_eq (by ring)⟩

end GsqgSingular.Propagator
