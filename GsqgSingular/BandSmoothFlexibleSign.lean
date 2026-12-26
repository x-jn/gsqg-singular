/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothFlexible
public import GsqgSingular.BandSmoothSignedGain
public import GsqgSingular.BandSmoothLiftJet

@[expose] public section

/-!
# Iterated sum and difference kernels with multipliers on I alone

A multiplier is a function admitting a uniformly bounded jet on I at
each order. Its values elsewhere do not enter the condition. Neither
the signs nor the frequencies need to be constant along a product.
-/

noncomputable section
open Set MeasureTheory Filter Real
namespace GsqgSingular.Band
open Horizontal Horizontal.VerticalJet Smooth

def UniformUpper (ε : ℝ) (A : ℕ → ℝ) (a : ℝ → ℂ) : Prop :=
  ∀ j : ℕ, ∃ v : UpperJet ε j, ‖v‖ ≤ A j ∧ EqOn (value 0 v) a (I ε)

variable {ε q R : ℝ} {φ : ℝ → ℝ} {P : Type*}

theorem UniformUpper.extension (s : Scales q R ε) {a : P → ℝ → ℂ} {p : P}
    {A : ℕ → ℝ} {w : ℝ} (hw : |w| = 1) (ha : UniformUpper ε A (a p)) :
    UniformJets ε A (upperExtension a (p,w)) := by
  intro j
  obtain ⟨v,hv,he⟩ := ha j
  refine ⟨extendJet s (-w) v,(extendJet_norm s ((abs_neg w).trans hw) v).trans hv,
    fun z hz => ?_⟩
  rw [extendJet_zero s _ _ hz]
  rcases hz with hz|hz
  · have hz' : -z ∈ I ε := lower_neg hz
    obtain ⟨h₁,h₂⟩ := upperMask_values s hz'
    rw [neg_neg] at h₂
    rw [lift_lower s hz,he hz']
    simp [upperExtension,h₁,h₂,Complex.real_smul]
  obtain ⟨h₁,h₂⟩ := upperMask_values s hz
  rw [lift_upper s hz,he hz]
  simp [upperExtension,h₁,h₂]

theorem sharp_T_jets (s : Scales q R ε) (h : Bump ε φ) (A : ℕ → ℝ)
    {m n : ℕ} (hn : (m:ℝ)+1/2 < n*(1-q)) :
    ∃ D > 0, ∀ (a : P → ℝ → ℂ) (p : ℕ → P) (k d : ℕ → ℝ),
      (∀ i < n, UniformUpper ε A (a (p i))) → (∀ i < n, 0 ≤ k i) →
      (∀ i, |d i| = 1) → ∀ f : Lp ℂ 2 (density φ),
      (∀ i < n, ∀ᵐ z ∂density φ,
        Integrable (signedRow q (k i) (d i) (signedChain (density φ) a q p k d f i) z)
          (density φ)) ∧
      ∃ v : UpperJet ε m, ‖v‖ ≤ D*‖f‖ ∧
        signedChain (density φ) a q p k d f n =ᵐ[density φ] value 0 v := by
  obtain ⟨D,hD,hg⟩ := sharp_graph_jets (P := P × ℝ) s h A hn
  refine ⟨D*2,by positivity,?_⟩
  intro a p k d ha hk hd f
  obtain ⟨F,hf,hF⟩ := fold_graph s h.profile (hd 0) f
  have hM (i : ℕ) (hi : i < n) :
      UniformJets ε A (upperExtension a (extensionIndex p d i)) :=
    (ha i hi).extension s (by simp [abs_mul,hd])
  obtain ⟨hi,v,hv,hv'⟩ := hg (upperExtension a) (extensionIndex p d) k hM hk F
  have he (i : ℕ) (hi' : i ≤ n) := Paired.chain (a := a) (n := i) s h p k d hd hf
    (fun j hj => hi j (hj.trans_le hi'))
  refine ⟨?_,restrictJet v,(restrictJet_norm _).trans (hv.trans ?_),?_⟩
  · intro i hi'
    filter_upwards [h.profile.strip,h.strip_ae.mpr (ae_restrict_of_ae (hi i hi'))] with z hz hi''
    exact ((he i hi'.le).integral s h.profile hz hi'').1
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hF hD.le
  filter_upwards [he n le_rfl,(ae_add_measure_iff.mp hv').1,h.profile.strip] with z hz hz' hz''
  exact hz.1.symm.trans (hz'.trans (restrictJet_zero _ hz'').symm)

end GsqgSingular.Band
