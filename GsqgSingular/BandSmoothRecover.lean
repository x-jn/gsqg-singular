/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothCoef
public import GsqgSingular.BandSmoothIteration

@[expose] public section

/-!
# Smooth reconstruction of the displacement from a scalar mode

The feedback equation lives on the entire line. On the support of
the profile derivative it is the original graph equation. The two
sides vanish identically at all other points, up to a common null set.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped ContDiff
namespace GsqgSingular.Band
open Horizontal.VerticalJet

variable {ε q R k B a : ℝ} {φ : ℝ → ℝ} {f g : ℝ → ℂ} {ν : Measure ℝ}

theorem GraphMode.smul_congr (hm : GraphMode ν q k B a f) {c : ℝ} (hc : c ≠ 0)
    (he : g =ᵐ[both ν] c • f) : GraphMode ν q k B a g := by
  refine ⟨(hm.1.const_smul c).ae_eq he.symm,?_,?_⟩
  · intro hz
    apply hm.2.1
    filter_upwards [he,hz] with z h₁ h₂
    exact (smul_eq_zero.mp (h₁.symm.trans h₂)).resolve_left hc
  filter_upwards [hm.2.2,he] with t ht he'
  have hrow : graphRow q k g t =ᵐ[both ν] (fun z => c • graphRow q k f t z) := by
    filter_upwards [he] with z hz
    rw [graphRow,hz,Pi.smul_apply,graphRow,mul_smul_comm]
  have hi : Integrable (fun z => c • graphRow q k f t z) (both ν) := ht.1.smul c
  refine ⟨hi.congr hrow.symm,?_⟩
  have hx := ht.2
  rw [graphAction] at hx
  rw [graphAction,integral_congr_ae hrow,integral_smul,he',Pi.smul_apply,
    mul_smul_comm,← smul_sub,mul_smul_comm,hx,mul_smul_comm]

theorem GraphMode.recover (hm : GraphMode (density φ) q k B a f)
    (s : Scales q R ε) (h : Bump ε φ) (hk : 0 < k) (hB : 0 ≤ B) :
    (f =ᵐ[both (density φ)] fun z =>
        Smooth.amplitude s φ (B,a) z * potential q k (scalarWave φ f) z) ∧
    scalarWave φ f =ᵐ[volume] fun z =>
        Smooth.feedback s φ (B,a) z * potential q k (scalarWave φ f) z := by
  have he : f =ᵐ[both (density φ)] fun z =>
      Smooth.amplitude s φ (B,a) z * potential q k (scalarWave φ f) z := by
    filter_upwards [hm.2.2,h.profile.both_domain] with z hz hz'
    let u := Smooth.speed q φ B z
    let w := potential q k (scalarWave φ f) z
    have h₁ := hz.2
    rw [graphAction,h.graph_potential s.thin q hk] at h₁
    change Complex.I * (k:ℂ) * (w - (u:ℂ)*f z) = ((k*a:ℝ):ℂ) * f z at h₁
    rw [Complex.ofReal_mul] at h₁
    have h₂ : w = ((u:ℂ) - Complex.I * (a:ℂ)) * f z := by
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hk.ne')
      linear_combination -Complex.I * h₁ + (k:ℂ) * (w - (u:ℂ)*f z) * Complex.I_sq
    change f z = Smooth.amplitude s φ (B,a) z * w
    rw [h₂,← mul_assoc,Smooth.amplitude_inverse s h hB hz',one_mul]
  refine ⟨he,?_⟩
  filter_upwards [(h.graph_ae s.thin).mp he] with z hz
  by_cases ht : evenBump φ z = 0
  · simp [scalarWave,Smooth.feedback,(h.b_sign s.thin z).deriv,ht]
  rw [scalarWave,Smooth.feedback,smul_mul_assoc,hz ht]

/-- Uniform smoothness of graph modes for bounded shear and phase
parameters, with no lower bound on the positive frequency. -/
theorem graph_regular (s : Scales q R ε) (h : Bump ε φ) (A M : ℝ) :
    ∃ D : ℕ → ℝ, ∀ k > 0, ∀ B ∈ Icc 0 A, ∀ a ∈ Icc (-A) A, ∀ f : ℝ → ℂ,
      GraphMode (density φ) q k B a f → (∫ z, ‖scalarWave φ f z‖) ≤ M →
      ∃ g : ℝ → ℂ, (g =ᵐ[both (density φ)] f) ∧ GraphMode (density φ) q k B a g ∧
        ContDiff ℝ ∞ g ∧ ∀ n : ℕ, ∀ z : ℝ, ‖iteratedDeriv n g z‖ ≤ D n := by
  let K := Icc 0 A ×ˢ Icc (-A) A
  have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨D,hD⟩ := Smooth.regularity s.exponent hc
    (Smooth.feedback_family s h K) (Smooth.amplitude_family s h K) M
  refine ⟨D,?_⟩
  intro k hk B hB a ha f hm hM
  obtain ⟨he,hf⟩ := hm.recover s h hk hB.1
  obtain ⟨g,hg,hd,hd'⟩ := hD (B,a) ⟨hB,ha⟩ k hk (scalarWave φ f)
    (h.scalarWave_integrable s.thin hm.1) hM hf
  have h₁ : g =ᵐ[both (density φ)] f := by
    refine EventuallyEq.trans ?_ he.symm
    exact (h.graph_ae s.thin).mpr (hg.mono fun _ hx _ => hx)
  have h₂ := hm.smul_congr (g := g) (one_ne_zero : (1:ℝ) ≠ 0) (by rwa [one_smul])
  exact ⟨g,h₁,h₂,hd,hd'⟩

end GsqgSingular.Band
