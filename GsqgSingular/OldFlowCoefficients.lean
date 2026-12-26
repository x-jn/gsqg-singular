/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowHull

@[expose] public section

/-!
# Explicit late weights from the expansion of the wave

Using sqrt(β₁/β₀) sqrt(r) + l⁻¹⁰⁰ instead of a regularized square root
has two advantages. Its derivative has no denominator and the loss from
the regularization is still integrable with the required powers of l.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MeasureTheory Filter Stretch MovingFrame

/-- κ is the square root of the ratio β₁ / β₀. -/
structure Coefficients (K β β₁ κ : ℝ) : Prop where
  large : 1 ≤ K
  shear : 0 < β
  shear_upper : β ≤ K
  pos : 0 < κ
  upper : κ ≤ K
  lower : 1 ≤ K * κ
  relation : β₁ = β * κ^2

/-- r is the amplitude, δ the relative error and σ⁴ the absolute error.
The signed lower-left model is ν β₁ r ξ, where ξ can vary freely. -/
structure Expansion (A : Entries) (K β β₁ ν r δ σ ξ : ℝ) : Prop where
  diag₁ : |A.a| ≤ ν * (K * (r + σ^4))
  diag₂ : |A.d| ≤ ν * (K * (r + σ^4))
  upper : |A.b - ν*β| ≤ ν * (K*δ)
  lower : |A.c - ν*(β₁*r*ξ)| ≤ ν * (K*(δ*r+σ^4))

def penalty (K δ σ ρ : ℝ) : ℝ := 4*K^2 * (δ*ρ + σ)
def scale (κ σ ρ : ℝ) : ℝ := κ*ρ + σ

variable {K β β₁ κ ν ρ δ σ ξ : ℝ} {A : Entries}

namespace Coefficients

theorem of_ratio (hK : 1 ≤ K) (hb : 0 < β) (hb' : β ≤ K)
    (hb₁ : 0 < β₁) (hu : β₁ ≤ β*K^2) (hl : β ≤ β₁*K^2) :
    Coefficients K β β₁ (√(β₁/β)) := by
  have hp := div_pos hb₁ hb
  have hk := zero_lt_one.trans_le hK
  have he := Real.sq_sqrt hp.le
  refine ⟨hK,hb,hb',Real.sqrt_pos.mpr hp,?_,?_,?_⟩
  · rw [Real.sqrt_le_iff]
    exact ⟨hk.le,(div_le_iff₀ hb).mpr (by linarith only [hu])⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow,he,← mul_div_assoc]
    exact (le_div_iff₀ hb).mpr (by linarith only [hl])
  · rw [he]
    field_simp

variable (h : Coefficients K β β₁ κ)
include h

theorem scale_sandwich (hr : 0 ≤ ρ) (hs : 0 ≤ σ) :
    σ ≤ scale κ σ ρ ∧ scale κ σ ρ ≤ K*ρ + σ ∧ ρ ≤ K * scale κ σ ρ := by
  have hk := zero_lt_one.trans_le h.large
  unfold scale
  refine ⟨le_add_of_nonneg_left (mul_nonneg h.pos.le hr),
    add_le_add (mul_le_mul_of_nonneg_right h.upper hr) le_rfl,?_⟩
  linarith only [mul_le_mul_of_nonneg_right h.lower hr,mul_nonneg hk.le hs]

theorem gap (hr : 0 ≤ ρ) (hs : 0 ≤ σ) :
    0 ≤ β * (scale κ σ ρ)^2 - β₁*ρ^2 ∧
      β * (scale κ σ ρ)^2 - β₁*ρ^2 ≤ 2*K*σ*scale κ σ ρ := by
  have he :
      β * (scale κ σ ρ)^2 - β₁*ρ^2 = β*σ*(scale κ σ ρ + κ*ρ) := by
    rw [h.relation,scale]
    ring
  rw [he]
  have hη := hs.trans (h.scale_sandwich hr hs).1
  have hp := h.pos
  have hb := h.shear
  constructor
  · positivity
  have hu := mul_le_mul_of_nonneg_right h.shear_upper
    (mul_nonneg hs (add_nonneg hη (mul_nonneg hp.le hr)))
  have hk := zero_lt_one.trans_le h.large
  rw [mul_assoc β σ]
  exact hu.trans (by unfold scale; linarith only [mul_nonneg hk.le (sq_nonneg σ)])

theorem sizes (hr : 0 ≤ ρ) (hd : ρ ≤ δ) (hd' : δ ≤ 1) (hs : 0 ≤ σ) (hs' : σ ≤ 1) :
    K*(ρ^2+σ^4) ≤ penalty K δ σ ρ ∧
    scale κ σ ρ * (K*δ) ≤ penalty K δ σ ρ ∧
    K*(δ*ρ^2+σ^4) + (β*(scale κ σ ρ)^2-β₁*ρ^2) ≤
      scale κ σ ρ * penalty K δ σ ρ := by
  have hk := zero_lt_one.trans_le h.large
  have hd₀ := hr.trans hd
  have he := h.scale_sandwich hr hs
  have hη := hs.trans he.1
  have hK : K ≤ K^2 := by nlinarith only [h.large]
  have h₁ : K*σ ≤ K^2*σ := mul_le_mul_of_nonneg_right hK hs
  have h₂ : K*σ*scale κ σ ρ ≤ K^2*σ*scale κ σ ρ := mul_le_mul_of_nonneg_right h₁ hη
  have h₃ : σ^4 ≤ σ^2 := pow_le_pow_of_le_one hs hs' (by decide)
  have h₄ : σ^4 ≤ σ*scale κ σ ρ :=
    h₃.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left he.1 hs)
  have h₅ : δ*ρ^2 ≤ K*(δ*ρ)*scale κ σ ρ := by
    linarith only [mul_le_mul_of_nonneg_left he.2.2 (mul_nonneg hd₀ hr)]
  unfold penalty
  refine ⟨?_,?_,?_⟩
  · have hl : ρ^2 + σ^4 ≤ δ*ρ+σ := add_le_add
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hd hr)
      (h₃.trans (by nlinarith only [hs,hs']))
    have hb := add_nonneg (mul_nonneg hd₀ hr) hs
    linarith only [mul_le_mul hK hl (add_nonneg (sq_nonneg _) (by positivity)) (sq_nonneg K),mul_nonneg (sq_nonneg K) hb]
  · linarith only [mul_le_mul_of_nonneg_right he.2.1 (mul_nonneg hk.le hd₀),
      mul_le_mul_of_nonneg_right hd' (mul_nonneg hk.le hs),h₁,
      mul_nonneg (sq_nonneg K) (mul_nonneg hd₀ hr),mul_nonneg (sq_nonneg K) hs]
  · linarith only [mul_le_mul_of_nonneg_left (add_le_add h₅ h₄) hk.le,
      (h.gap hr hs).2,h₂,mul_nonneg (mul_nonneg (sq_nonneg K) hs) hη,
      mul_nonneg (mul_nonneg (sq_nonneg K) (mul_nonneg hd₀ hr)) hη]

end Coefficients


namespace Expansion

variable (h : Coefficients K β β₁ κ) (hn : 0 ≤ ν)
  (hr : 0 ≤ ρ) (hd : ρ ≤ δ) (hd' : δ ≤ 1) (hs : 0 ≤ σ) (hs' : σ ≤ 1)

include h hn hr hd hd' hs hs' in
theorem shifted (p : Expansion A K β β₁ ν (ρ^2) δ σ ξ) :
    |A.a| ≤ ν*penalty K δ σ ρ ∧ |A.d| ≤ ν*penalty K δ σ ρ ∧
    |scale κ σ ρ * A.b - ν*β*scale κ σ ρ| ≤ ν*penalty K δ σ ρ ∧
    |A.c - ν*(β₁*ρ^2*ξ)| + ν*(β*scale κ σ ρ^2-β₁*ρ^2) ≤
      scale κ σ ρ*(ν*penalty K δ σ ρ) := by
  obtain ⟨hl,hu,he⟩ := h.sizes hr hd hd' hs hs'
  have hη := hs.trans (h.scale_sandwich hr hs).1
  have h₁ := mul_le_mul_of_nonneg_left hl hn
  refine ⟨p.diag₁.trans h₁,p.diag₂.trans h₁,?_,?_⟩
  · rw [mul_comm (ν*β),← mul_sub,abs_mul,abs_of_nonneg hη]
    linarith only [mul_le_mul_of_nonneg_left p.upper hη,mul_le_mul_of_nonneg_left hu hn]
  · linarith only [p.lower,mul_le_mul_of_nonneg_left he hn]

include h hn hr hd hd' hs hs' in
theorem central (p : Expansion A K β β₁ ν (ρ^2) δ σ 1) :
    Central A (scale κ σ ρ) (ν*β*scale κ σ ρ) (ν*penalty K δ σ ρ) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := p.shifted h hn hr hd hd' hs hs'
  refine ⟨h₁,h₂,h₃,?_⟩
  have he := (h.gap hr hs).1
  rw [show A.c - scale κ σ ρ*(ν*β*scale κ σ ρ) =
    A.c - ν*(β₁*ρ^2*1) - ν*(β*scale κ σ ρ^2-β₁*ρ^2) by ring]
  exact (abs_sub _ _).trans (by rwa [abs_of_nonneg (mul_nonneg hn he)])

include h hn hr hd hd' hs hs' in
theorem channel (p : Expansion A K β β₁ ν (ρ^2) δ σ ξ) (hξ : |ξ| ≤ 1) :
    Channel A (scale κ σ ρ) (ν*β*scale κ σ ρ) (ν*penalty K δ σ ρ) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := p.shifted h hn hr hd hd' hs hs'
  refine ⟨h₁,h₂,?_,?_⟩
  · have hη := hs.trans (h.scale_sandwich hr hs).1
    have hu := abs_sub_abs_le_abs_sub (scale κ σ ρ * A.b) (ν*β*scale κ σ ρ)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hn h.shear.le) hη)] at hu
    linarith only [hu,h₃]
  · have hy : 0 ≤ ν*(β₁*ρ^2) := by
      rw [h.relation]
      exact mul_nonneg hn (mul_nonneg (mul_nonneg h.shear.le (sq_nonneg _)) (sq_nonneg _))
    have hu := abs_sub_abs_le_abs_sub A.c (ν*(β₁*ρ^2*ξ))
    have hv : |ν*(β₁*ρ^2*ξ)| ≤ ν*(β₁*ρ^2) := by
      rw [← mul_assoc,abs_mul,abs_of_nonneg hy]
      exact mul_le_of_le_one_right hy hξ
    linarith only [hu,hv,h₄,mul_nonneg hn (h.gap hr hs).1]

end Expansion

end GsqgSingular.OldFlow
end
