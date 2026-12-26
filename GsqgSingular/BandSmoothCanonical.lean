/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothAngle

@[expose] public section

/-! # Canonical graph, phase and value of its potential -/

noncomputable section
open Set MeasureTheory Filter Real
open scoped InnerProductSpace ContDiff
namespace GsqgSingular.Band
open Horizontal.VerticalJet

variable {ε q R : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]

theorem smooth_phase_graph (s : Scales q R ε) (h : Bump ε φ) :
    ∃ c > 0, ∃ d > 0, ∃ C > 0, ∃ D : ℕ → ℝ, ∀ k μ : ℝ,
      ∀ x y : Space (density φ), 3/4 * kc (density φ) q 0 ≤ k → 0 < μ →
      ⟪e (density φ),x⟫_ℝ = 1 → Mode (density φ) q k 0 μ x y →
      ∃ (f : ℝ → ℂ) (t : ℝ), 0 < t ∧ (f =ᵐ[both (density φ)] t • parity x y) ∧
        SmoothWave ε φ q k μ f ∧
        (∀ z ∈ I ε, c ≤ (f z).re ∧ (f z).im ∈ Icc (d*μ) (C*μ)) ∧
        (∀ m, JetBound ε f m (D m) ∧ JetBound ε (imaginary f) m (μ*D m)) ∧
        ∃ (ξ η : ℝ → ℝ) (N : ℝ), ContDiff ℝ ∞ ξ ∧ ContDiff ℝ ∞ η ∧
          (ξ =ᵐ[density φ] phaseXi s h.profile (k,0)) ∧
          (η =ᵐ[density φ] phaseEta s h.profile (k,0)) ∧
          0 < N ∧ IsGreatest ((fun z => ‖phaseGraph μ ξ η z‖) '' domain ε) N ∧
          EqOn (phaseGraph μ ξ η) (N • f) (domain ε) ∧
          Integrable (fun z => G q k z * ξ z) (density φ) ∧
          potential q k (scalarWave φ f) 0 =
            ((2/N * ∫ z, G q k z * ξ z ∂density φ:ℝ):ℂ) ∧
          2/N * (∫ z, G q k z * ξ z ∂density φ) ∈
            Icc (2 * (G q R 2 * c)) (2 * base q (3/4)) := by
  obtain ⟨c,hc,A,ha⟩ := smooth_high_line s h
  obtain ⟨b,hb,C,hC,hb'⟩ := high_angle s h
  obtain ⟨D,hd⟩ := smooth_high_imaginary s h
  obtain ⟨_,_,hp⟩ := smooth_phase_pair s h
  refine ⟨c,hc,b*c,mul_pos hb hc,C,hC,fun m => max (A m) (D m),?_⟩
  intro k μ x y hk hμ hx hm
  have hk' := (mul_pos (by norm_num : (0:ℝ) < 3/4)
    (kc_pos s h.profile le_rfl (Bstar_pos s h.profile))).trans_le hk
  have hx' : x ≠ 0 := fun he => by simp [he] at hx
  have hu := (mode_in_band s h.profile hk' le_rfl hμ hx' hm).le
  obtain ⟨f,t,ht,he,hw,hl,hj⟩ := ha k μ x y hk hμ hx hm
  obtain ⟨ξ,η,hξ,hη,hξ',hη',_⟩ := hp k 0 hk' le_rfl hu
  obtain ⟨N,hN,hmax,hf,_,hi,ht'⟩ := hw.phase_formula s h hk' hu hμ hx hm ht he
    hξ'.continuous hη'.continuous hξ hη
  obtain ⟨he',hv⟩ := hw.center s h hk' (hu.trans (kc_lt s h.profile le_rfl).le) hc hl
  rw [ht'] at he' hv
  refine ⟨f,t,ht,he,hw,?_,?_,ξ,η,N,hξ',hη',hξ,hη,hN,hmax,hf,hi,he',hv⟩
  · intro z hz
    obtain ⟨hl',hu'⟩ := hb' hk hμ hx hm ht he hw z hz
    refine ⟨hl z hz,?_,hu'.trans (mul_le_of_le_one_right (mul_pos hC hμ).le
      ((Complex.re_le_norm _).trans (hw.upper z (Or.inr hz))))⟩
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_left (hl z hz) (mul_pos hb hμ).le).trans hl'
  intro m
  exact ⟨(hj m).weaken (le_max_left _ _),
    (hd k μ x y hk hμ hx hm f t ht he hw m).weaken
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hμ.le)⟩

end GsqgSingular.Band
