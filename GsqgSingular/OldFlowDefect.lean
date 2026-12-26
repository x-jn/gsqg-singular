/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowPlane

@[expose] public section

/-!
# Absorbing the two scalar approximation errors

The threshold is a single power of the old Q even after differentiating
the physical velocity. Positivity of the speed on the wave interval has
a quantitative lower bound and is used to absorb the absolute defect.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MovingFrame Stretch
open OldField (Control Harmonic Solenoidal)
set_option maxRecDepth 4096

variable {q p μ N A B C J E ξ ε β K l r t a S T w α f : ℝ}
    {V : Point → Point} {U : Velocity} {F : Field} {x : Point}
    {M D : ℝ → Mat} {G : Frame T M} {H : Frame T D} {s ν : ℝ → ℝ}
    {b g : Field}

def mismatch (p μ N ε : ℝ) := (p⁻¹)^510 + μ*N*ε

theorem before_error (hp : 1 ≤ p) (hμ : |μ| ≤ 4*p^3) (hN : 0 ≤ N)
    (he : 0 ≤ ε) (he' : ε ≤ (p⁻¹)^510) (hk : 1+4*N ≤ K) :
    mismatch p μ N ε ≤ K*(p⁻¹)^500 := by
  have hp₀ := zero_lt_one.trans_le hp
  have hi := inv_pos.mpr hp₀
  have hi' := inv_le_one_of_one_le₀ hp
  have h₁ := pow_le_pow_of_le_one hi.le hi' (by decide : 500 ≤ 510)
  have h₂ : p^3 * (p⁻¹)^510 ≤ (p⁻¹)^500 := by
    rw [show (510:ℕ) = 3+507 by decide,pow_add,← mul_assoc,← mul_pow,
      mul_inv_cancel₀ hp₀.ne',one_pow,one_mul]
    exact pow_le_pow_of_le_one hi.le hi' (by decide)
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_right ((le_abs_self μ).trans hμ) hN)
    he' he (by positivity : 0 ≤ 4*p^3*N)
  unfold mismatch
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_right h₂ hN,
    mul_le_mul_of_nonneg_right hk (pow_nonneg hi.le 500)]

theorem late_error (hl : 1 ≤ l) (hp : l ≤ p) (hμ : 1/2 ≤ μ) (hN : 0 ≤ N)
    (hr : 0 ≤ r) (he : ε ≤ (l⁻¹)^30*r+(p⁻¹)^510) :
    mismatch p μ N ε ≤ μ*((2+N)*((l⁻¹)^30*r+(l⁻¹)^400)) := by
  have hl₀ := zero_lt_one.trans_le hl
  have hp₀ := hl₀.trans_le hp
  have hi := inv_pos.mpr hl₀
  have hμ' : 0 ≤ μ := by linarith only [hμ]
  have h₁ : (p⁻¹)^510 ≤ (l⁻¹)^400 :=
    (pow_le_pow_left₀ (inv_pos.mpr hp₀).le
      (show p⁻¹ ≤ l⁻¹ by simpa only [one_div] using one_div_le_one_div_of_le hl₀ hp)
      510).trans
      (pow_le_pow_of_le_one hi.le (inv_le_one_of_one_le₀ hl) (by decide))
  have h₂ := mul_le_mul_of_nonneg_left
    (he.trans (add_le_add (le_refl _) h₁)) (mul_nonneg hμ' hN)
  have h₃ := mul_le_mul_of_nonneg_right hμ (pow_nonneg hi.le 400)
  unfold mismatch
  linarith only [h₁,h₂,h₃,mul_nonneg hμ' (mul_nonneg (pow_nonneg hi.le 30) hr)]

theorem Defect.late
    (h : Defect α μ r (mismatch p μ N ε) (mismatch p μ N ε) b g V x)
    (hl : 1 ≤ l) (hp : l ≤ p) (hμ : 1/2 ≤ μ) (hN : 0 ≤ N)
    (hr : 0 ≤ r) (he : ε ≤ (l⁻¹)^30*r+(p⁻¹)^510) :
    WaveDefect α l μ r (2+N) b g V x := by
  have he' := late_error hl hp hμ hN hr he
  have h₀ : 0 ≤ μ := by linarith only [hμ]
  have h₁ := pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hl))
    (inv_le_one_of_one_le₀ hl) (n := 30)
  refine h.mono (he'.trans ?_) he'
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_of_le_one_left hr h₁) le_rfl) (by positivity)) h₀

theorem FrameBounds.early_of_defect (hF : FrameBounds G H a l p J f K s ν)
    (h : Defect α (ν t) 0 E (mismatch p (ν t) N ε) b g (G.residual w U t) (G.B w t x))
    (hb : OldField.Shear A b) (ha : 1 < α) (hc : Control α C)
    (hu : Solenoidal (U t)) (ht : t ∈ Icc 0 T) (hp : 1 ≤ p)
    (hN : 0 ≤ N) (he : 0 ≤ ε) (he' : ε ≤ (p⁻¹)^510)
    (hk : 4*C*A ≤ K) (hk' : 1+4*N ≤ K) :
    EarlyDerivative G U w t K p x :=
  h.early hb ha hc hu (zero_le_one.trans hp) (hF.speed_upper _ ht) hk
    (before_error hp (hF.speed_upper _ ht) hN he he' hk')

theorem FrameBounds.late_of_defect (hF : FrameBounds G H a l p J f K s ν)
    (h : Defect α (ν t) (wave l⁻¹ f (s t)) (mismatch p (ν t) N ε)
      (mismatch p (ν t) N ε) b g V x)
    (hr : Range K l p q T) (ht : t ∈ Icc a T)
    (hN : 0 ≤ N) (he : ε ≤ (l⁻¹)^30*wave l⁻¹ f (s t)+(p⁻¹)^510) :
    WaveDefect α l (ν t) (wave l⁻¹ f (s t)) (2+N) b g V x := by
  have hl : 1 ≤ l := by linarith only [hr.large]
  exact h.late hl ((le_self_pow₀ hl (by decide : (201:ℕ) ≠ 0)).trans hr.room)
    (hF.speed_lower _ ht) hN (hF.clock.wave_upper ht).1 he

end GsqgSingular.OldFlow
end
