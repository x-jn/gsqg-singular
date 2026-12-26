/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphFourier

@[expose] public section

/-!
# Identification with periodic convolution in dx

Even if the observation point lies at an endpoint of the cell, no
translated bump from a neighbouring copy contributes inside the
indicator interval. Equality at the limiting support radius is allowed.
-/

noncomputable section
open Set MeasureTheory
namespace GsqgSingular.LateGraph
open Horizontal.Capped (Grid)

def scaled (Δ x : ℝ) := Δ⁻¹ * bump (x/Δ)

def circleBump (G : Grid) (Δ x : ℝ) :=
  AddCircle.liftIco G.period (-(G.period/2)) (scaled Δ) (x : AddCircle G.period)

theorem circleBump_periodic (G : Grid) (Δ : ℝ) :
    Function.Periodic (circleBump G Δ) G.period := by
  intro x
  rw [circleBump,circleBump,AddCircle.coe_add_period]

variable {G : Grid} {Δ x : ℝ} {i : ℕ}

theorem scaled_zero (hΔ : 0 < Δ) (hx : 1/8*Δ ≤ |x|) : scaled Δ x = 0 := by
  have h : 1/8 ≤ |x/Δ| := by rwa [abs_div,abs_of_pos hΔ,le_div_iff₀ hΔ]
  rw [scaled,bump_zero h,mul_zero]

theorem circleBump_eq (Δ : ℝ) (hx : |x| ≤ G.period/2) :
    circleBump G Δ x = scaled Δ x := by
  have he : scaled Δ (-(G.period/2)) = scaled Δ (-(G.period/2)+G.period) := by
    rw [show -(G.period/2)+G.period = G.period/2 by ring, scaled, scaled,
      neg_div, bump_even _]
  rw [circleBump]
  rw [abs_le] at hx
  rcases lt_or_eq_of_le hx.2 with h|h
  · exact AddCircle.liftIco_coe_apply ⟨hx.1,by linarith⟩
  · rw [← AddCircle.liftIoc_eq_liftIco he]
    have hp := G.period_pos
    exact AddCircle.liftIoc_coe_apply ⟨by linarith,by linarith⟩

theorem circleBump_margins (hΔ : 0 < Δ) (h : 1/8*Δ ≤ G.period/2)
    (hx : |x| ≤ G.period-1/8*Δ) : circleBump G Δ x = scaled Δ x := by
  rcases le_or_gt |x| (G.period/2) with h₀|h₀
  · exact circleBump_eq Δ h₀
  rw [scaled_zero hΔ (h.trans h₀.le)]
  rw [abs_le] at hx
  rcases lt_abs.mp h₀ with h₁|h₁
  · rw [← (circleBump_periodic G Δ).sub_eq x,
      circleBump_eq Δ (G := G) (abs_le.mpr ⟨by linarith,by linarith⟩),
      scaled_zero hΔ (le_abs.mpr (.inr (by linarith)))]
  · rw [← circleBump_periodic G Δ x,
      circleBump_eq Δ (G := G) (abs_le.mpr ⟨by linarith,by linarith⟩),
      scaled_zero hΔ (le_abs.mpr (.inl (by linarith)))]

theorem circleBump_mass (hΔ : 0 < Δ) (h : 1/8*Δ ≤ G.period/2) :
    (∫ x in G.cell, circleBump G Δ x) = 1 := by
  have he : (∫ x in G.cell, circleBump G Δ x) = ∫ x, scaled Δ x := by
    have hz : ∀ x, x ∉ G.cell → scaled Δ x = 0 := by
      intro x hx
      exact scaled_zero hΔ (h.trans (le_of_not_gt fun hh => hx (abs_le.mp hh.le)))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    exact setIntegral_congr_fun measurableSet_Icc fun x hx => circleBump_eq Δ (abs_le.mpr hx)
  rw [he]
  unfold scaled
  rw [integral_const_mul,Measure.integral_comp_div,abs_of_pos hΔ,
    smul_eq_mul,bump_mass,mul_one,inv_mul_cancel₀ hΔ.ne']

theorem central_convolution_dx (hΔ : 0 < Δ) (i : ℕ) (x : ℝ) :
    central Δ i x = ∫ t in -(((i:ℝ)+2)*Δ)..((i:ℝ)+2)*Δ, scaled Δ (x-t) := by
  rw [central,window_convolution]
  simp only [scaled,sub_div]
  rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.inv_smul_integral_comp_div (fun t => bump (x/Δ-t)),
    neg_div,mul_div_cancel_right₀ _ hΔ.ne']

def indicatorCell (Δ : ℝ) (i : ℕ) := Icc (-(((i:ℝ)+2)*Δ)) (((i:ℝ)+2)*Δ)

theorem Fits.room (hG : Fits G Δ i) (hΔ : 0 < Δ) :
    ((i:ℝ)+2)*Δ ≤ G.period/2 ∧ 1/8*Δ ≤ G.period/2 := by
  unfold Fits at hG
  constructor <;> nlinarith [mul_pos (show 0 < (i:ℝ)+2 by positivity) hΔ]

theorem eta_convolution_dx (hΔ : 0 < Δ) (hG : Fits G Δ i) (x : ℝ) :
    eta G Δ i x = ∫ t in G.cell, (indicatorCell Δ i).indicator
      (fun t => circleBump G Δ (x-t)) t := by
  let y := AddCircle.equivIco G.period (-(G.period/2)) (x : AddCircle G.period)
  have he : ((y:ℝ) : AddCircle G.period) = (x : AddCircle G.period) := AddCircle.coe_equivIco
  have hy : |(y:ℝ)| ≤ G.period/2 := abs_le.mpr ⟨y.property.1,by linarith [y.property.2]⟩
  have hy' : eta G Δ i x = eta G Δ i (y:ℝ) := by rw [eta,eta,he]
  have hh := hG.room hΔ
  have hs : indicatorCell Δ i ⊆ G.cell := Icc_subset_Icc (neg_le_neg hh.1) hh.1
  rw [hy',eta_eq Δ i hy,central_convolution_dx hΔ,
    intervalIntegral.integral_of_le (neg_le_self (by positivity)),
    ← integral_Icc_eq_integral_Ioc, setIntegral_indicator (show MeasurableSet (indicatorCell Δ i) from measurableSet_Icc),
    inter_eq_right.mpr hs]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  have hr : |(y:ℝ)-t| ≤ G.period-1/8*Δ := by
    have hm : |t| ≤ ((i:ℝ)+2)*Δ := abs_le.mpr ht
    unfold Fits at hG
    linarith [abs_sub (y:ℝ) t]
  rw [← circleBump_margins hΔ hh.2 hr, circleBump,circleBump,
    AddCircle.coe_sub, AddCircle.coe_sub, he]

end GsqgSingular.LateGraph
