/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldField
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Oriented velocity integral between two graphs

The two evaluations of the prepared stream function differ by the
oriented integral of the first velocity component with a minus sign.
Comparison to the original velocity keeps the vertical separation of
the two graphs as a factor, even when it vanishes or changes sign.
-/

noncomputable section
open Set Filter Real MeasureTheory
open scoped ContDiff
namespace GsqgSingular.PreparedOld
open Causal.Exterior PacketBudget

variable {α C₀ C H l x a b : ℝ}

def flux (F : Point → Point) (x a b : ℝ) := ∫ s in b..a, -(F (x,s)).1

theorem flux_interior {R : ℝ} {F : Point → Point}
    (hR : 2 ≤ R) (hx : |x| ≤ R) (ha : |a| ≤ 2) (hb : |b| ≤ 2)
    (h : ContinuousOn F (box R)) :
    IntervalIntegrable (fun s => -(F (x,s)).1) volume b a := by
  have hm : MapsTo (fun s => (x,s)) (uIcc b a) (box R) := by
    intro s hs
    have h₀ : |s| ≤ 2 := abs_le.mpr (uIcc_subset_Icc (abs_le.mp hb) (abs_le.mp ha) hs)
    exact mem_box_iff.mpr ⟨by dsimp; linarith,by dsimp; linarith⟩
  exact (h.comp (continuous_const.prodMk continuous_id).continuousOn hm).fst.neg.intervalIntegrable

theorem flux_stream {φ : Field} (h : ContDiff ℝ ∞ φ) (x a b : ℝ) :
    flux (Synthesis.rotatedGradient φ) x a b = φ (x,a) - φ (x,b) := by
  have hc : Continuous fun s => -(Synthesis.rotatedGradient φ (x,s)).1 :=
    ((stream_smooth h).continuous.comp (continuous_const.prodMk continuous_id)).fst.neg
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => φ (x,s))
    (fun s _ => ?_) (hc.intervalIntegrable _ _)
  change HasDerivAt _ (- -pD true φ (x,s)) _
  rw [neg_neg]
  exact hasDerivAt_pD_one h (x,s)

theorem flux_compare {F G : Point → Point} {R δ : ℝ}
    (hR : 2 ≤ R) (hx : |x| ≤ R) (ha : |a| ≤ 2) (hb : |b| ≤ 2)
    (hF : ContinuousOn F (box R)) (hG : ContinuousOn G (box R))
    (he : ∀ s, |s| ≤ 2 → ‖F (x,s) - G (x,s)‖ ≤ δ) :
    |flux F x a b - flux G x a b| ≤ δ * |a-b| := by
  rw [← Real.norm_eq_abs,flux,flux,← intervalIntegral.integral_sub
    (flux_interior hR hx ha hb hF) (flux_interior hR hx ha hb hG)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
  have h₀ : |s| ≤ 2 := abs_le.mpr (uIcc_subset_Icc (abs_le.mp hb) (abs_le.mp ha) (uIoc_subset_uIcc hs))
  rw [neg_sub_neg,norm_sub_rev]
  exact (norm_fst_le _).trans (he s h₀)

theorem field_flux (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H)
    (hC : 0 < C) (hC₀ : 1 ≤ C₀) :
    ∀ᶠ l : ℝ in atTop, ∀ (P : Input α C₀ l) (lam : ℝ),
      0 < lam → lam ≤ exp ((2*H+1)*l) →
      ∀ F : Point → Point, EqOn (coord P []) F (box (boxSize α l)) →
      ∀ x a b : ℝ, |x| ≤ boxSize α l → |a| ≤ 2 → |b| ≤ 2 →
        |stream C H lam P (x,a) - stream C H lam P (x,b) - flux F x a b| ≤
          exp (-100000*mass C l) * |a-b| := by
  filter_upwards [stream_shape ha hu hH hC hC₀,field_approx ha hu hH hC hC₀ 0,
    scale_choice ha hu hH hC (zero_lt_one.trans_le (const_ge hC₀)) 0]
    with l hs he hc P lam h₁ h₂ F hf x a b hx hy hz
  have hr := hc.1
  have hs' := (hs P lam h₁).1
  have hF := (coord_smooth (box_pos α l) P []).continuousOn.congr hf.symm
  rw [← flux_stream hs' x a b]
  refine flux_compare hr hx hy hz (stream_smooth hs').continuous.continuousOn hF ?_
  intro s hs
  rw [← hf (show (x,s) ∈ box (boxSize α l) from
    mem_box_iff.mpr ⟨by dsimp; linarith, by dsimp; linarith⟩)]
  exact he P lam h₁ h₂ [] le_rfl (x,s) hx hs

end GsqgSingular.PreparedOld
