/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszUnitMatrix

@[expose] public section

/-!
# Periodic shear, tuned frequency, unit graph and physical growing scalar

The integer is selected before the desired positive reduced growth rate.
The equation of the perturbation is linearized at the steady shear.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Scales Bump density d floorK kc tauSq)
open Horizontal.VerticalJet (domain)

variable {α R ε : ℝ} {φ : ℝ → ℝ}

theorem unit_torus (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    let b := kc (density φ) (α-1) 0
    let a := 3/4*b
    ∃ (μ₀ c C : ℝ) (D : ℕ → ℝ), 0 < μ₀ ∧ 0 < c ∧ 0 < C ∧ (∀ j, 0 < D j) ∧
      0 < centerFloor (α-1) R a ∧
      HasDerivWithinAt (fun k => tauSq (density φ) (α-1) k 0) (-c) (Iic b) b ∧
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ μ ∈ Ioo 0 μ₀, ∃ k ∈ Ioo a R,
        let L := movingLength n k
        let δ := k/n
        let f := steadyScalar φ α L δ
        let u := steadyVelocity φ α L δ
        |k-(b-μ^2/c)| ≤ C*(μ^4+(n:ℝ)^(-(α+1))) ∧
        0 < δ ∧ δ*L = 2*π ∧ δ*n = k ∧ mean f = 0 ∧ Function.Even f ∧
        (∀ T : ℝ, 0 < T → Solves α f T (fun _ => f) (fun _ => u)) ∧
        0 < (fderiv ℝ u 0 (0,1)).1 ∧
        AtRate (density φ) (periodicWeak (density φ) α L k) μ ∧
        ∃ e, UnitMode φ α L δ a R ε μ n e ∧
          (∀ j, ∀ z ∈ domain ε, atJet e j μ (D j) z) ∧ ScalarMatrix φ α L δ a R μ n e D := by
  intro b a
  have hb : 0 < b := Band.kc_pos s p.profile le_rfl (Band.Bstar_pos s p.profile)
  have h₀ : 0 < a := by unfold a; positivity
  have hK := Band.floorK_pos s h₀
  have hd := Band.d_pos s.exponent
  obtain ⟨μ₀,c,C,hμ₀,hc,hC,hder,h⟩ := signed_frequency ha hu s p
  obtain ⟨D,hD,hj⟩ := uniform_matrix s p h₀
  refine ⟨min μ₀ (min 1 (d (α-1)/8)),c,C,D,lt_min hμ₀ (lt_min zero_lt_one (by positivity)),
    hc,hC,hD,centerFloor_pos s h₀,hder,?_⟩
  have h₁ := (movingPrice_limit ha R).const_mul 8
  have h₂ := (movingPrice_limit ha R).const_mul 4
  rw [mul_zero] at h₁ h₂
  filter_upwards [h,h₁.eventually (gt_mem_nhds hd),h₂.eventually (gt_mem_nhds hK),
    uniform_shear ha hu s p,eventually_gt_atTop (0:ℕ)] with n hn hd' hK' hβ hn'
  refine ⟨hn',?_⟩
  intro μ hμ
  obtain ⟨hm,hm',hs⟩ := (show μ < μ₀ ∧ μ < 1 ∧ μ < d (α-1)/8 by
    simpa only [lt_min_iff] using hμ.2)
  obtain ⟨k,hk,he,hat,e,hg⟩ := hn.2 μ ⟨hμ.1,hm⟩
  have hk' := h₀.trans hk.1
  obtain ⟨_,hδ,_,hL,hper,hk''⟩ := movingLength_facts hk' (by linarith [hn.1,hk.2] : 5*k < n)
  rw [Int.cast_natCast] at hk''
  have hL' : 10 < movingLength n k := by linarith [two_le_pi]
  obtain ⟨g,hg'⟩ := hg.normalize s p h₀ hm'.le
  refine ⟨k,hk,he,hδ,hper,hk'',steady_mean hL' hδ hper s.thin p,steady_even _ _ _ _,
    fun T hT => steady_solves ha hu hL' hδ hper s.thin p hT,?_,hat,g,hg',?_⟩
  · rw [steady_matrix ha hu hL hδ hper s p]
    simp only [mul_one]
    exact hβ k ⟨hk',hk.2.le⟩
  have hr := (periodic_rows s p.profile h₀ (show k ∈ Icc a R from ⟨hk.1.le,hk.2.le⟩)
    (moving_small ha hu s p hk' hk.2.le hn.1 (by norm_num))
    (moving_small ha hu s p hk' hk.2.le hn.1 (by norm_num)) (le_of_lt hd') (le_of_lt hK')).2
  exact hj hL hδ hper (by rw [hk'']; exact ⟨hk.1.le,hk.2.le⟩) hμ.1 hm'.le
    (by linarith only [hs]) (by rw [hk'']; exact hr) hg'

end GsqgSingular.Riesz
