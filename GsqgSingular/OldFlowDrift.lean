/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowLateBox
public import GsqgSingular.OldFlowTransform

@[expose] public section

/-!
# From the velocity expansion on the plateau to the late exit barriers
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MovingFrame Stretch
set_option maxRecDepth 4096

variable {a b t f K D w T r : ℝ} {s ν k : ℝ → ℝ} {U : Velocity}
  {M : ℝ → Mat} (F : Frame T M)

/-- Raw physical/strip velocity estimates on the late rectangle. -/
structure Plateau (U : Velocity) (w a b t f K : ℝ) (s ν : ℝ → ℝ) (u : ℝ → ℝ) : Prop where
  stretch : ∀ r ∈ Ioo a b, |chi (M r) (F.e r)| ≤ (K/8)*t^43*ν r
  shear : ∀ r ∈ Ioo a b, |MovingFrame.shear (M r) (F.e r)| ≤ (K/8)*ν r
  base : ∀ y : ℝ, |y| < t^37 → |u y| ≤ (K/8)*|y|
  residual : ∀ r ∈ Ioo a b, ∀ z : Point, |z.1| < (t⁻¹)^6 → |z.2| < t^37 →
    ‖F.residual w U r z - ν r • (u z.2, (0:ℝ))‖ ≤ (K/8)*(wave t f (s r) + t^400)*ν r

variable {F} {u : ℝ → ℝ}

theorem Plateau.components (h : Plateau F U w a b t f K s ν u)
    (hclock : LateClock a b t f K s ν)
    (hr : r ∈ Ioo a b) (z : Point) (hx : |z.1| < (t⁻¹)^6) (hy : |z.2| < t^37) :
    |(moving F w U r z).1| ≤ horizontal K t ν r ∧
    |(moving F w U r z).2| ≤ vertical K t f s ν r := by
  have hr' := Ioo_subset_Icc_self hr
  have ht := hclock.pos
  have hk := zero_lt_one.trans_le hclock.large
  have hn := hclock.speed _ hr'
  have hres := h.residual _ hr z hx hy
  have h₁ : |(F.residual w U r z).1 - ν r*u z.2| ≤
      (K/8)*(wave t f (s r) + t^400)*ν r := (norm_fst_le _).trans hres
  have h₂ : |(F.residual w U r z).2| ≤ (K/8)*(wave t f (s r) + t^400)*ν r := by
    simpa using (norm_snd_le _).trans hres
  obtain ⟨hw₀,hw₁⟩ := hclock.wave_upper hr'
  have hw : wave t f (s r) + t^400 ≤ 2*t^37 := by
    linarith only [hw₁,pow_le_pow_of_le_one ht.le hclock.small (by decide : 37 ≤ 78),
      pow_le_pow_of_le_one ht.le hclock.small (by decide : 37 ≤ 400)]
  have hv := mul_nonneg (mul_nonneg hk.le (add_nonneg hw₀
    (pow_nonneg ht.le 400))) hn
  refine ⟨?_,?_⟩
  · have hχ : |2*chi (M r) (F.e r)*z.1| ≤ 2*(K/8)*t^37*ν r := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (h.stretch _ hr) (by norm_num))
        hx.le (abs_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    have hb : |MovingFrame.shear (M r) (F.e r)*z.2| ≤ (K/8)*ν r*t^37 := by
      rw [abs_mul]
      exact mul_le_mul (h.shear _ hr) hy.le (abs_nonneg _) (by positivity)
    have hu : |ν r*u z.2| ≤ ν r * ((K/8)*t^37) := by
      rw [abs_mul,abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left ((h.base _ hy).trans
        (mul_le_mul_of_nonneg_left hy.le (by positivity))) hn
    have he : |(F.residual w U r z).1| ≤ (K/8)*(2*t^37)*ν r + ν r*((K/8)*t^37) := by
      have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
        (show 0 ≤ K/8 by positivity)) hn
      linarith only [h₁,hu,hs,abs_sub_abs_le_abs_sub (F.residual w U r z).1 (ν r*u z.2)]
    change |2*chi (M r) (F.e r)*z.1 + MovingFrame.shear (M r) (F.e r)*z.2 +
      (F.residual w U r z).1| ≤ K*t^37*ν r
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hχ hb))
      he).trans ?_)
    linarith only [mul_nonneg (mul_nonneg hk.le (pow_nonneg ht.le 37)) hn]
  · change |0 + (F.residual w U r z).2| ≤ K*(wave t f (s r)+t^400)*ν r
    rw [zero_add]
    linarith only [h₂,hv]

theorem Plateau.zone (h : Plateau F U w a b t f K s ν u) (hclock : LateClock a b t f K s ν)
    (hD : 0 ≤ D) (hk : ∀ r ∈ Icc a b, k r / F.δ w r ≤ D) :
    LateZone (moving F w U) (fun r => k r / F.δ w r)
      (horizontal K t ν) (vertical K t f s ν) a b ((t⁻¹)^6) (t^37) D :=
  ⟨hD,hk,hclock.horizontal_budget,hclock.vertical_budget,fun _ hr => h.components hclock hr⟩

end GsqgSingular.OldFlow
end
