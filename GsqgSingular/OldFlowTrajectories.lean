/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowConfinement
public import GsqgSingular.OldFlowDrift
public import GsqgSingular.OldFlowMargins

@[expose] public section

/-!
# Physical trajectory theorem with the actual powers of the preceding scale

The early estimate needs the derivatives on the square of half-width one quarter only.
The late estimate needs the velocity on the open exit rectangle only.
Both estimates are valid on any prefix where these hypotheses hold.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MovingFrame
set_option maxRecDepth 4096

variable {T a b t K J₀ l p q f w m : ℝ} {M : ℝ → Mat}
  {s ν k u : ℝ → ℝ} {U : Velocity} {x y : Point} (F : Frame T M)

def centre (w r : ℝ) : Set Point := (F.B w r) ⁻¹' Metric.closedBall 0 (1/4)

theorem centre_convex (w r : ℝ) : Convex ℝ (centre F w r) :=
  (convex_closedBall _ _).linear_preimage (F.B w r).toLinearMap

theorem zero_centre (w r : ℝ) : (0:Point) ∈ centre F w r := by
  simp [centre,Metric.mem_closedBall]

theorem centre_mem (hw : 0 < w) (ht : t ∈ Icc 0 T)
    (hm : Margins K J₀ l p) (hl : 1 ≤ l)
    (hg : F.g t ≤ oldStretch J₀ l) (hx : ‖x‖ < radius l) :
    F.A w t (F.g t ^ 2 • x) ∈ centre F w t := by
  rw [centre,mem_preimage,F.B_A hw ht,Metric.mem_closedBall,dist_zero_right,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have ht' : 2*target l ≤ 1 := hm.late.trans (pow_le_one₀
    (inv_nonneg.mpr (zero_le_one.trans hl)) (inv_le_one_of_one_le₀ hl))
  have hy := mul_le_mul (pow_le_pow_left₀ (F.positive _ ht).le hg 2)
    hx.le (norm_nonneg _) (sq_nonneg _)
  linarith only [hy,hm.physical,ht']

/-- In original coordinates, with the size of the initial datum charged
against the very same budget as forcing and jumps. The theorem can be
applied at either side of any jump, by taking that path prefix. -/
theorem trajectories
    (hsize : Range K l p q T) (hmarg : Margins K J₀ l p)
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hw : 0 < w)
    (hm : ContinuousOn M (Icc 0 T))
    (hclock : LateClock a T l⁻¹ f K s ν)
    (hr : ∀ r s, 0 ≤ r → r ≤ s → s ≤ T → F.g r ≤ 2*F.g s)
    (hg : ∀ r ∈ Icc 0 (min a b), F.g r ≤ oldStretch J₀ l)
    (hk : ∀ r ∈ Icc 0 b, k r / F.δ w r ≤ separation l)
    (hu : ∀ r ∈ Ioo 0 (min a b), U r 0 = 0)
    (hc : ∀ r ∈ Ioo 0 (min a b), ContinuousOn (fderiv ℝ (U r)) (centre F w r))
    (hd : ∀ r ∈ Ioo 0 (min a b), ∀ x ∈ centre F w r, DifferentiableAt ℝ (U r) x)
    (hs : ∀ r ∈ Ioo 0 (min a b), ∀ x ∈ centre F w r,
      Shear (localEntry F r (fderiv ℝ (U r) x)) (chi (M r) (F.e r)) (p^4) ((p⁻¹)^10))
    (hplateau : Plateau F U w a b l⁻¹ f K s ν u)
    (h : Reach U k 0 x t y m) (ht : t ≤ b)
    (hk₀ : 0 < k 0) (hbudget : normE x / k 0 + m ≤ allowance l) :
    (t ≤ a → |(F.B w t y).1| + |(F.B w t y).2| ≤ target l) ∧
    (a ≤ t → |(F.B w t y).1| < l^6 ∧ |(F.B w t y).2| < (l⁻¹)^37) := by
  have hl : 0 < l := by linarith only [hsize.large]
  have hp : 1 ≤ p := by linarith only [hsize.old_large]
  have h₀ := le_min ha.1 hb.1
  have h₁ : min a b ≤ b := min_le_right _ _
  have h₂ := h₁.trans hb.2
  have hz := early_zone F hw h₀ h₂ hm (fun _ _ h' h'' h''' => hr _ _ h' h'' (h'''.trans h₂))
    (B := p^4) (E := (p⁻¹)^10) (R := radius l) (D := separation l) (by positivity) (by positivity)
    (exp_pos _).le (exp_pos _).le
    (fun _ h' => hk _ (Icc_subset_Icc_right h₁ h'))
    (fun _ _ => centre_convex F w _)
    (fun r hr' _ hx => centre_mem F hw (Icc_subset_Icc_right h₂ (Ioo_subset_Icc_self hr'))
      hmarg (by linarith only [hsize.large]) (hg r (Ioo_subset_Icc_self hr')) hx)
    (fun _ _ => zero_centre F w _) hu hc hd hs
  have hsmall := hmarg.early_charge hsize h₀ h₂ (B := p^4) (E := (p⁻¹)^10)
    (by positivity) le_rfl (by positivity) le_rfl
  have hi : 0 ≤ normE x / k 0 := div_nonneg (normE_nonneg _) hk₀.le
  have hx : normE x ≤ k 0 * (normE x / k 0) := (mul_div_cancel₀ _ hk₀.ne').ge
  constructor
  · intro hta
    have ht₀ := left_mem_Icc.mpr hb.1
    have hδ := F.δ_pos hw (Icc_subset_Icc_right hb.2 ht₀)
    have hx' : normE (F.B w 0 x) ≤ (k 0 / F.δ w 0) * (normE x / k 0) := by
      rw [normE_B F hw (Icc_subset_Icc_right hb.2 ht₀),div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hx hδ.le
    exact early_confinement F h₀ h₂ hm hz hg hsmall hmarg.physical
      (h.moving F le_rfl (ht.trans hb.2) hw hm) (le_min hta ht) hi hx' hbudget
  · intro hat
    have hab := hat.trans ht
    have hc' := hclock.restrict ⟨hab,hb.2⟩
    have hlate := hplateau.zone hc' (D := separation l) (exp_pos _).le
      (fun _ h' => hk _ (Icc_subset_Icc_left ha.1 h'))
    obtain ⟨hh,hv⟩ := hc'.late_margins hmarg.small (hmarg.late_charge hl.le hp)
    rw [min_eq_left hab] at hz hg hsmall
    have hy := (confinement F ha.1 hab hb.2 hw hm hz hlate hg hsmall hmarg.physical
      hh hv h ht hi hx hbudget).2 hat
    simpa only [inv_inv] using hy

end GsqgSingular.OldFlow
end
