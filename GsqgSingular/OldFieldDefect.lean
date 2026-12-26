/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldApprox
public import GsqgSingular.OldFieldExpansion

@[expose] public section

/-!
# The ordered layers and the shear-wave decomposition

The perturbation enters through the scalar profiles in the scaled
rectangle. The cost for its leading term is a pointwise bound and the
cost for transport of the strip is an unnormalized local L² bound.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.OldField
open MovingFrame Synthesis Stretch Causal.Exterior
open PV.Convolution (exteriorVelocity)

variable {α r μ ε E F A B C N K δ σ κ β : ℝ} {x v : Point} {J : Mat} {f g : Field}

private theorem compose_error {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u y z : V}
    (hμ : 0 ≤ μ) (hu : ‖u - μ • y‖ ≤ E + μ*F) (hy : ‖y-z‖ ≤ ε) :
    ‖u - μ • z‖ ≤ E + μ*(F+ε) := by
  refine (norm_sub_le_norm_sub_add_norm_sub u (μ • y) (μ • z)).trans ?_
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hμ,mul_add,← add_assoc]
  exact add_le_add hu (mul_le_mul_of_nonneg_left hy hμ)

theorem physical_linearization (ha : 1 < α) (hb : α < 2) :
    ∃ A B C D : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
    ∀ {δ Δ d ν ρ H R L a ε η b c r ξ : ℝ} {e p x : Point} {M : Mat}
      {S : Finset ℕ} {g : ℕ → Field} {w k l : ℕ → ℝ} {u : ℕ → Point}
      {f G W F Y : Field},
      Layers α ρ H S g w k l u → 0 < R → 0 < Δ → 0 < d →
      dot p p = 1 → Measurable G → (∀ y, |G y| ≤ ν*Δ^α) →
      (∀ y, G (-y) = G y) → 4*δ*R ≤ ρ/4 → ‖fderiv ℝ (old α S g) 0 - M‖ ≤ η →
      Profile δ L ε e f W → 0 ≤ a → x ∈ box R → ‖x‖ ≤ L/2 → |x.2| ≤ 1/4 →
      Uniform b F → Uniform c Y → 0 ≤ ξ →
      (∀ z ∈ Metric.closedBall (0 : Point) L, |W z - F z - r*Y z| ≤ ξ) →
      let V := scaled δ e M (old α S g + a • velocity α f +
        exteriorVelocity α (Δ*d) (transpose p) G)
      let μ := a * δ^(-α)
      let E := 4*η + A*H*R*(δ/ρ) + B*ν*d^(-α)
      let H₁ := C*(ε + L^(1-α)) + D*((1+(b+|r| * c))*L^(1-α)+ξ)
      ‖V x - μ • (safe α F x + r • safe α Y x)‖ ≤ E * ‖x‖ + μ*H₁ ∧
      ‖fderiv ℝ V x - μ • (fderiv ℝ (safe α F) x + r • fderiv ℝ (safe α Y) x)‖ ≤
        E + μ*H₁ := by
  obtain ⟨A,B,C,hA,hB,hC,h⟩ := plateau_comparison ha hb
  obtain ⟨D,hD,ht⟩ := local_linearization ha hb
  refine ⟨A,B,C,D,hA,hB,hC,hD,?_⟩
  intro δ Δ d ν ρ H R L a ε η b c r ξ e p x M S g w k l u f G W F Y
    hl hr hΔ hd hp hG hν ho hbox hM hf h₀ hx hL hy hF hY hξ hlocal V μ E H₁
  have hμ : 0 ≤ μ := mul_nonneg h₀ (Real.rpow_nonneg hf.scale.le _)
  have hflat : Flat W x := by
    apply hf.model.flat _ hy
    have hh := (norm_fst_le x).trans hL
    rw [Real.norm_eq_abs] at hh
    linarith only [hh,hf.length]
  obtain ⟨h₁,h₂⟩ := h hl hr hΔ hd hp hG hν ho hbox hM hf h₀ hx hL hy
  obtain ⟨h₃,h₄⟩ := ht ⟨hf.measurable,hf.bound⟩ hflat hF hY hf.length hξ hL hlocal
  change ‖V x - μ • planeVelocity α W x‖ ≤ E*‖x‖ + μ*C*(ε+L^(1-α)) at h₁
  change ‖fderiv ℝ V x - μ • fderiv ℝ (planeVelocity α W) x‖ ≤ E + μ*C*(ε+L^(1-α)) at h₂
  rw [mul_assoc μ C] at h₁ h₂
  exact ⟨compose_error hμ h₁ h₃,compose_error hμ h₂ h₄⟩

theorem late_estimate (hf : Shear A f) (hg : Harmonic B κ g) (ha : 1 < α)
    (hc : Control α C) (hμ : 0 < μ) (hr : 0 ≤ r) (hr' : r ≤ δ)
    (hd : δ ≤ 1) (hs : σ^4 ≤ δ) (hy : |x.2| ≤ δ) (hN : 0 ≤ N)
    (hβ : |β₁ α g - β| ≤ N*δ)
    (hv : ‖v - μ • (safe α f x + r • safe α g x)‖ ≤ μ*(N*(r+σ^4)))
    (hJ : ‖J - μ • (fderiv ℝ (safe α f) x + r • fderiv ℝ (safe α g) x)‖ ≤
      μ*(N*(δ*r+σ^4))) (hK : 2*N + C*(A+B) ≤ K) :
    ‖v - μ • (shearField α f x.2,0)‖ ≤ K*(r+σ^4)*μ ∧
    OldFlow.Expansion (entries (μ⁻¹ • J)) K (β₀ α f) β 1 r δ σ (Real.cos (κ*x.1)) := by
  refine ⟨?_,expansion hf hg ha hc hr hr' hd hs hy hN hβ (normalize hμ hJ) hK⟩
  have h₁ := leading_drift hf hg.toUniform ha hc (normalize hμ hv)
  rw [abs_of_nonneg hr] at h₁
  have hC := hc.pos
  have hA := hf.nonneg
  have hB := hg.nonneg
  have h₂ : N*(r+σ^4) + r*(C*B) ≤ K*(r+σ^4) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hK (by positivity))
    linarith only [show 0 ≤ N*(r+σ^4) by positivity,show 0 ≤ C*A*(r+σ^4) by positivity,
      show 0 ≤ C*B*σ^4 by positivity]
  calc
    _ = ‖μ • (μ⁻¹ • v - (shearField α f x.2,0))‖ := by
      rw [smul_sub,smul_inv_smul₀ hμ.ne']
    _ ≤ _ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hμ,mul_comm _ μ]
      exact mul_le_mul_of_nonneg_left (h₁.trans h₂) hμ.le

end GsqgSingular.OldField
end
