/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothPhase
public import GsqgSingular.BandSmoothHigh

@[expose] public section

/-!
# Formula for the graph in terms of the normalized pair

The response vector in the real pair has an extra inverse factor of
the phase speed. We track this factor before taking the maximum on
the closed domain. The formula holds for any continuous versions
of the two normalized components.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace GsqgSingular.Band
open Horizontal.VerticalJet

def phaseGraph (μ : ℝ) (ξ η : ℝ → ℝ) (z : ℝ) : ℂ :=
  (Real.sign z:ℂ) * (ξ |z|:ℂ) + Complex.I * ((μ*η |z|:ℝ):ℂ)

theorem phaseGraph_neg (μ : ℝ) (ξ η : ℝ → ℝ) (z : ℝ) :
    phaseGraph μ ξ η (-z) = -conj (phaseGraph μ ξ η z) := by
  simp [phaseGraph,Real.sign_neg]
  ring

variable {ε q R k μ t : ℝ} {φ ξ η : ℝ → ℝ} {f : ℝ → ℂ}
  [IsProbabilityMeasure (density φ)] {x y : Space (density φ)}

theorem SmoothWave.phase_formula (hw : SmoothWave ε φ q k μ f)
    (s : Scales q R ε) (h : Bump ε φ) (hk : 0 < k) (hc : k ≤ kc (density φ) q 0)
    (hμ : 0 < μ) (hx : ⟪e (density φ),x⟫_ℝ = 1) (hm : Mode (density φ) q k 0 μ x y)
    (ht : 0 < t) (he : f =ᵐ[both (density φ)] t • parity x y)
    (hξ : Continuous ξ) (hη : Continuous η)
    (hξ' : ξ =ᵐ[density φ] phaseXi s h.profile (k,0))
    (hη' : η =ᵐ[density φ] phaseEta s h.profile (k,0)) :
    ∃ N > 0, IsGreatest ((fun z => ‖phaseGraph μ ξ η z‖) '' domain ε) N ∧
      EqOn (phaseGraph μ ξ η) (N • f) (domain ε) ∧
      (∀ z ∈ I ε, ξ z = N*(f z).re ∧ μ*η z = N*(f z).im) ∧
      Integrable (fun z => G q k z * ξ z) (density φ) ∧
      centerMass φ q k f = (2/N) * ∫ z, G q k z * ξ z ∂density φ := by
  let a := phaseScale s h.profile (k,0)
  have ha : 0 < a := phaseScale_pos s h.profile (z := (k,0)) ⟨hk,le_rfl,hc⟩
  let N := a/t
  have hN : 0 < N := div_pos ha ht
  obtain ⟨_,hx',hy'⟩ := (hm.level s h.profile hμ hx).pair_unique s h.profile hk le_rfl
    (levelVector_spec s h.profile (z := (k,0)) ⟨hk,le_rfl,hc⟩)
  rw [phaseXi,← hx'] at hξ'
  rw [phaseEta,← hy'] at hη'
  have hf : Continuous f := hw.smooth.continuous
  have hr : ∀ z ∈ I ε, (ξ z,μ*η z) = (N*(f z).re,N*(f z).im) := by
    refine h.eqOn_of_ae s.pos (f := fun z => (ξ z,μ*η z))
      (g := fun z => (N*(f z).re,N*(f z).im)) (by fun_prop) (by fun_prop) ?_
    filter_upwards [h.profile.strip,(ae_add_measure_iff.mp he).1,hξ',hη',
      Lp.coeFn_smul a x,Lp.coeFn_smul a (μ⁻¹ • y),Lp.coeFn_smul μ⁻¹ y] with
        z hz he' h₁ h₂ h₃ h₄ h₅
    change ξ z = (a • x : Space (density φ)) z at h₁
    change η z = (a • (μ⁻¹ • y) : Space (density φ)) z at h₂
    rw [he',Pi.smul_apply,parity_pos _ _ (by linarith [(s.point hz).1]),h₁,h₂,h₃,h₄,
      Pi.smul_apply,Pi.smul_apply,h₅,Pi.smul_apply]
    simp [N,Complex.real_smul]
    constructor <;> field_simp
  have hc' (z : ℝ) (hz : z ∈ I ε) : ξ z = N*(f z).re ∧ μ*η z = N*(f z).im :=
    Prod.mk.inj (hr z hz)
  have hp (z : ℝ) (hz : z ∈ I ε) : phaseGraph μ ξ η z = N • f z := by
    have hz' : 0 < z := by linarith [(s.point hz).1]
    rw [phaseGraph,abs_of_pos hz',Real.sign_of_pos hz',(hc' z hz).1,(hc' z hz).2]
    apply Complex.ext <;> simp [Complex.real_smul]
  have hall : EqOn (phaseGraph μ ξ η) (N • f) (domain ε) := by
    rintro z (hz|hz)
    · have hn : -z ∈ I ε := ⟨by linarith [hz.2],by linarith [hz.1]⟩
      rw [Pi.smul_apply,← neg_neg z,phaseGraph_neg,hp _ hn,hw.symmetry z (Or.inl hz)]
      simp [Complex.real_smul]
    exact hp _ hz
  refine ⟨N,hN,?_,hall,hc',?_,?_⟩
  · obtain ⟨z,hz,hz'⟩ := hw.attains
    refine ⟨⟨z,hz,?_⟩,?_⟩
    · dsimp only
      rw [hall hz,Pi.smul_apply,norm_smul,hz',mul_one,Real.norm_of_nonneg hN.le]
    rintro w ⟨u,hu,rfl⟩
    dsimp only
    rw [hall hu,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hN.le]
    exact mul_le_of_le_one_right hN.le (hw.upper _ hu)
  · have h₁ := (integrable_add_measure.mp
      ((graph_row_continuous s h hf.continuousOn k).1 0)).1
    refine (h₁.re.const_mul N).congr (h.profile.strip.mono fun z hz => ?_)
    have hz' : 0 < z := by linarith [(s.point hz).1]
    simp [graphRow,abs_of_pos hz',Real.sign_of_pos hz',(hc' z hz).1,mul_left_comm]
  have hi : (∫ z, G q k z * ξ z ∂density φ) =
      N * ∫ z, G q k z * (f z).re ∂density φ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (h.profile.strip.mono fun z hz => ?_)
    dsimp only
    rw [(hc' z hz).1,mul_left_comm]
  rw [centerMass,hi,← mul_assoc,div_mul_cancel₀ _ hN.ne']

end GsqgSingular.Band
