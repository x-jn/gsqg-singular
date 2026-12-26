/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszPositiveMode
public import GsqgSingular.RieszLinearResult

@[expose] public section

/-!
# The positive transverse entry of the selected growing wave
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology ContDiff ComplexConjugate
namespace GsqgSingular.Riesz
open Band (Scales Bump density kc d floorK tauSq)

variable {α R ε a k L δ μ : ℝ} {n : ℕ} {φ : ℝ → ℝ} {e : ℝ → ℂ}

theorem UpperMode.sign (H : UpperMode φ α L δ a R ε μ n e)
    (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ)
    (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π) (hk : δ*n ∈ Ioc 0 R) :
    let k := δ*n
    let F := graphDensity φ L e
    let P := modeRe α L k F 0
    Linearized α (steadyScalar φ α L δ) (steadyVelocity φ α L δ)
      (perturbation α δ (k*μ) n F) (perturbationVelocity α δ (k*μ) n F) ∧
      (∃ A : ℝ, 0 < A ∧ ∀ t, perturbation α δ (k*μ) n F t (0,δ) = -A*exp (k*μ*t)) ∧
      modeIm α L k F 0 = 0 ∧ 0 < 2*Band.G (α-1) R 2 * upperFloor (α-1) R ∧
      2*Band.G (α-1) R 2 * upperFloor (α-1) R ≤ P ∧
      ∀ r : ℝ, let M := linearMatrix φ α L δ (k*μ) n F r
        M.c = 2*r*k^2*P ∧ (0 < r → 0 < M.c) := by
  obtain ⟨he,hr,hg,_,hw⟩ := H
  have h₀ : 10 < L := by linarith [two_le_pi]
  have hn : (n:ℤ) ≠ 0 := by
    intro h
    have := hk.1
    rw [← Int.cast_natCast,h,Int.cast_zero,mul_zero] at this
    exact (lt_irrefl _ this)
  have h₁ := graphProduct_smooth p he
  have hc := upperFloor_pos s
  obtain ⟨ht,hP⟩ := graph_center_lower ha hu h₀ s p hk.1 hk.2 h₁ hr hc (fun y hy => (hw y hy).1)
  have h₂ := hc.trans_le (hw 1 ⟨by linarith [s.pos],by linarith [s.pos]⟩).1
  refine ⟨?_,pointwise_growth h₀ hδ s.pos s.thin p h₂ _ _ _,?_,ht,hP,?_⟩
  · apply graphIdentity.solution ha hu h₀ hδ hper hn s.thin p h₁ hr
    simpa only [Int.cast_natCast] using hg
  · exact profileMode_real (graphDensity_symmetry h₀ s.thin p hr) _ _ _
  intro r
  have hh := congrArg Stretch.Entries.c (linearMatrix_eq ha hu hL hδ hper hn s p
    (graphDensity_periodic _ _ _) (graphDensity_smooth h₀ s.thin p h₁) (δ*n*μ) r)
  simp only [Int.cast_natCast] at hh
  refine ⟨hh,fun h => ?_⟩
  rw [hh]
  exact mul_pos (mul_pos (mul_pos (by norm_num) h) (sq_pos_of_pos hk.1)) (ht.trans_le hP)

theorem signed_frequency (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    let b := kc (density φ) (α-1) 0
    let a := 3/4*b
    ∃ μ₀ c C : ℝ, 0 < μ₀ ∧ 0 < c ∧ 0 < C ∧
      HasDerivWithinAt (fun k => tauSq (density φ) (α-1) k 0) (-c) (Iic b) b ∧
      ∀ᶠ n : ℕ in atTop, 5*R < n ∧ ∀ μ ∈ Ioo 0 μ₀, ∃ k ∈ Ioo a R,
        |k-(b-μ^2/c)| ≤ C*(μ^4+(n:ℝ)^(-(α+1))) ∧
        AtRate (density φ) (periodicWeak (density φ) α (movingLength n k) k) μ ∧
        ∃ e : ℝ → ℂ, UpperMode φ α (movingLength n k) (k/n) a R ε μ n e := by
  intro b a
  have hb : 0 < b := Band.kc_pos s p.profile le_rfl (Band.Bstar_pos s p.profile)
  have h₀ : 0 < a := by unfold a; positivity
  have hu' := Band.floorK_pos s h₀
  have hd := Band.d_pos s.exponent
  let B := (floorK (α-1) R a/2)*(d (α-1)/4)/4
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨μ₀,c,C,hμ₀,hc,hC,hD,h⟩ := prescribed_periodic ha hu s p
  refine ⟨min μ₀ (√B),c,C,lt_min hμ₀ (sqrt_pos.mpr hB),hc,hC,hD,?_⟩
  have h₁ := (movingPrice_limit ha R).const_mul 8
  have h₂ := (movingPrice_limit ha R).const_mul 4
  rw [mul_zero] at h₁ h₂
  filter_upwards [h,h₁.eventually (gt_mem_nhds hd),h₂.eventually (gt_mem_nhds hu')]
    with n hn hn' hn''
  refine ⟨hn.1,?_⟩
  intro μ hμ
  have hs : μ^2 ≤ B := by
    rw [← sq_sqrt hB.le]
    exact pow_le_pow_left₀ hμ.1.le (hμ.2.le.trans (min_le_right _ _)) 2
  unfold B at hs
  obtain ⟨k,hk,he,hm⟩ := hn.2 μ ⟨hμ.1,hμ.2.trans_le (min_le_left _ _)⟩
  exact ⟨k,hk,he,hm,positive_mode ha hu s p h₀ hn.1 ⟨hk.1.le,hk.2.le⟩ hμ.1
    (by linarith only [hs]) (le_of_lt hn') (le_of_lt hn'') hm⟩

end GsqgSingular.Riesz
