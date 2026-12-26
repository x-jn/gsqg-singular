/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldWaveSign
public import GsqgSingular.GraphKernelSelected
public import GsqgSingular.OldFlowCoefficients

@[expose] public section

/-!
# A uniform choice of the two coefficients on the upper branch

All constants are chosen before prescribing the small positive growth
parameter. In particular the ratio used in the late matrix estimate
is bounded above and away from zero by the same constants for all
selected waves.
-/

noncomputable section
open Set Real MeasureTheory
namespace GsqgSingular.OldField
open GraphLevel FirstProfile

variable {α f lo hi κ e μ R : ℝ} {φ : ℝ → ℝ} {u : ℝ → ℂ}

theorem ratio_interval {β l : ℝ} (hb : 0 < β) (hl : 0 < l) (h : ℝ) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ β' ∈ Icc l h,
      OldFlow.Coefficients K β β' (√(β'/β)) := by
  let K₀ := max (max 1 β) (max (h/β) (β/l))
  have hk : 1 ≤ K₀ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨K₀,hk,?_⟩
  intro K hK b hmem
  have hk' := hk.trans hK
  have hk₂ : K₀ ≤ K^2 := hK.trans (le_self_pow₀ hk' (by decide))
  have h₁ : h/β ≤ K^2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hk₂
  have h₂ : β/l ≤ K^2 := ((le_max_right _ _).trans (le_max_right _ _)).trans hk₂
  refine OldFlow.Coefficients.of_ratio hk' hb
    (((le_max_right _ _).trans (le_max_left _ _)).trans hK) (hl.trans_le hmem.1) ?_ ?_
  · rw [mul_comm]
    exact hmem.2.trans ((div_le_iff₀ hb).mp h₁)
  · rw [mul_comm]
    exact ((div_le_iff₀ hl).mp h₂).trans (mul_le_mul_of_nonneg_left hmem.1 (sq_nonneg _))

theorem uniform_coefficients (ha : 1 < α) (hu : α < 2) (hl : 0 < lo) (hh : lo ≤ hi)
    (hk : 0 < κ) (he : 0 < e) (he' : e ≤ 1/10) (hp : Band.Bump e φ) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ {f μ : ℝ} {u : ℝ → ℂ}, f ∈ Icc lo hi →
      Band.SmoothWave e φ (α-1) f μ u → (∀ y ∈ Band.I e, κ ≤ (u y).re) →
      let β := β₀ α (strip φ)
      let β' := β₁ α (harmonic f (signedDensity φ) u)
      OldFlow.Coefficients K β β' (√(β'/β)) := by
  have hfloor := waveFloor_pos ha hu (hl.le.trans hh) hk
  have hb := shear_positive ha hu hp he' he
  obtain ⟨K₀,hK₀,hK⟩ := ratio_interval hb
    (by positivity : 0 < 2*lo^2 * waveFloor α hi κ) (4*hi^2 * waveCap α)
  refine ⟨K₀,hK₀,?_⟩
  intro K hK' f μ u hf hw hr
  exact hK K hK' _ (eigen_shear ha hu hl hf hk he he' hp hw hr).2.2

theorem selected_coefficients (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (hp : Band.Bump e φ) :
    let k₀ := Band.kc (Band.density φ) (α-1) 0
    0 < k₀ ∧ ∃ hν : IsProbabilityMeasure (Band.density φ),
    ∃ a B c μ₀ K₀ : ℝ, ∃ D : ℕ → ℝ, 0 < a ∧ 0 < B ∧ 0 < c ∧ 0 < μ₀ ∧ 1 ≤ K₀ ∧
    ∀ μ ∈ Ioo 0 μ₀, ∃ f ∈ Ioo (3/4*k₀) k₀,
      @Band.tauSq (Band.density φ) hν (α-1) f 0 = μ^2 ∧
      |f - (k₀ - μ^2/a)| ≤ B*μ^4 ∧
      ∃ u : ℝ → ℂ, Band.SmoothWave e φ (α-1) f μ u ∧
        (∀ m, Band.JetBound e u m (D m)) ∧ (∀ y ∈ Band.I e, c ≤ (u y).re) ∧
        let β := β₀ α (strip φ)
        let β' := β₁ α (harmonic f (signedDensity φ) u)
        ∀ K ≥ K₀, OldFlow.Coefficients K β β' (√(β'/β)) := by
  intro k₀
  obtain ⟨hν,hk,a,B,c,μ₀,_,_,_,_,D,ha',hB,hc,hμ₀,_,_,_,_,_,hw⟩ :=
    GraphKernel.selected_branch s hp
  have h₀ : 0 < k₀ := hk
  have hl : 0 < 3/4*k₀ := by positivity
  obtain ⟨K₀,hK,h⟩ := uniform_coefficients ha hu hl (by linarith : 3/4*k₀ ≤ k₀)
    hc s.pos s.thin hp
  refine ⟨h₀,hν,a,B,c,μ₀,K₀,D,ha',hB,hc,hμ₀,hK,?_⟩
  intro μ hμ
  obtain ⟨f,hf,ht,hs,u,hu',hj,hr,_⟩ := hw μ hμ
  exact ⟨f,hf,ht,hs,u,hu',hj,hr,fun K hK' => h K hK' (Ioo_subset_Icc_self hf) hu' hr⟩

theorem exists_selected (ha : 1 < α) (hu : α < 2) :
    ∃ (R e : ℝ) (φ : ℝ → ℝ), Band.Scales (α-1) R e ∧ Band.Bump e φ ∧
      ∃ μ₀ K₀ : ℝ, ∃ D : ℕ → ℝ, 0 < μ₀ ∧ 1 ≤ K₀ ∧
      ∀ μ ∈ Ioo 0 μ₀, ∃ (f : ℝ) (u : ℝ → ℂ), 0 < f ∧
        Band.SmoothWave e φ (α-1) f μ u ∧ (∀ m, Band.JetBound e u m (D m)) ∧
        let β := β₀ α (strip φ)
        let β' := β₁ α (harmonic f (signedDensity φ) u)
        ∀ K ≥ K₀, OldFlow.Coefficients K β β' (√(β'/β)) := by
  obtain ⟨R,e,he,hs⟩ := Band.scales_exist (FirstProfile.exponent ha hu)
  obtain ⟨φ,hp⟩ := Band.bump_exists he
  have s := hs e he le_rfl
  obtain ⟨hk,_,_,_,_,μ₀,K₀,D,_,_,_,hμ₀,hK,hw⟩ := selected_coefficients ha hu s hp
  refine ⟨R,e,φ,s,hp,μ₀,K₀,D,hμ₀,hK,?_⟩
  intro μ hμ
  obtain ⟨f,hf,_,_,u,hu',hj,_,hc⟩ := hw μ hμ
  exact ⟨f,u,lt_trans (mul_pos (by norm_num) hk) hf.1,hu',hj,hc⟩

end GsqgSingular.OldField
end
