/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyTerms

@[expose] public section

/-!
# Prescribed trace and source in a fixed vertical slab

The horizontal width is charged only through its square root. The
spatial exponential is identically one on these two supports.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff
namespace GsqgSingular.EarlyEnergy
open GlobalEnergy (Word jet indices)

def rect (R : ℝ) : Set Point := Icc (-R,-2) (R,2)

variable {u Ω : Field} {m : ℕ} {B R p h A : ℝ} {w : Word}

theorem mem_rect {z : Point} : z ∈ rect R ↔ |z.1| ≤ R ∧ |z.2| ≤ 2 := by
  rw [rect, Icc_prod_eq]
  exact and_congr abs_le.symm abs_le.symm

theorem volume_rect (hR : 0 ≤ R) : volume.real (rect R) = 8*R := by
  rw [measureReal_def, rect, Icc_prod_eq, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (neg_le_self hR)),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2 - -2)]
  ring

theorem rect_integral (hR : 0 ≤ R) (hc : ContinuousOn u (rect R))
    (hb : ∀ x ∈ rect R, |u x| ≤ B) :
    (∫ x in rect R, u x ^ 2) ≤ 8*R*B^2 := by
  have hK : IsCompact (rect R) := isCompact_Icc
  have hi := setIntegral_mono_on ((hc.pow 2).integrableOn_compact hK (μ := volume))
    ((continuousOn_const (c := B^2)).integrableOn_compact hK) hK.measurableSet
    (fun x hx => sq_le_sq.mpr ((hb x hx).trans (le_abs_self _)))
  rwa [setIntegral_const, volume_rect hR, smul_eq_mul] at hi

structure Localized (m : ℕ) (R B : ℝ) (u : Field) : Prop extends Cb m u B where
  width : 0 ≤ R
  support : tsupport u ⊆ rect R

theorem Localized.plain (hu : Localized m R B u) (w : Word) (x : Point)
    (hx : x ∉ rect R) : jet 1 w u x = 0 :=
  Classical.byContradiction fun hh =>
    hx (hu.support (GlobalEnergy.jet_support 1 w u (subset_tsupport _ hh)))

theorem Localized.compact (hu : Localized m R B u) : HasCompactSupport u :=
  (isCompact_Icc : IsCompact (rect R)).of_isClosed_subset (isClosed_tsupport _) hu.support

theorem Localized.flat (hu : Localized m R B u)
    (hΩ : ∀ z : Point, |z.1| ≤ R → Ω z = 1) (w : Word) :
    Ω * jet 1 w u = jet 1 w u := by
  funext x
  rw [Pi.mul_apply]
  by_cases h : x ∈ rect R
  · rw [hΩ _ (mem_rect.mp h).1, one_mul]
  · rw [hu.plain w x h, mul_zero]

theorem Localized.area_le (hu : Localized m R B u)
    (hΩ : ∀ z : Point, |z.1| ≤ R → Ω z = 1) (hw : w.length ≤ m) :
    area (Ω * jet 1 w u) ≤ 8*R*B^2 := by
  rw [hu.flat hΩ, area, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := rect R) (fun x hx => by rw [hu.plain w x hx, sq, zero_mul])]
  exact rect_integral hu.width (jet_cont hu.reg hw).continuousOn (fun x _ => hu.bound w hw x)

theorem Localized.norm_le (hu : Localized m R B u)
    (hΩ : ∀ z : Point, |z.1| ≤ R → Ω z = 1) (hw : w.length ≤ m) :
    norm₂ (Ω * jet 1 w u) ≤ √(8*R)*B := by
  have hB := hu.nonneg
  have hR := hu.width
  refine (Real.sqrt_le_sqrt (hu.area_le hΩ hw)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hB]

def modes (m : ℕ) : ℝ := (indices m).card

theorem modes_nonneg (m : ℕ) : 0 ≤ modes m := Nat.cast_nonneg _

theorem Localized.trace (hu : Localized m R B u)
    (hΩ : ∀ z : Point, |z.1| ≤ R → Ω z = 1)
    (hp : 0 < p) (hh : 0 < h) (hc : Caps m p h A) :
    sumArea m Ω u p h ≤ modes m * (A^2 * (8*R*B^2)) := by
  unfold sumArea
  have hle : ∀ w ∈ indices m, weightedArea Ω u p h w ≤ A^2 * (8*R*B^2) := by
    intro w hw
    have h := GlobalEnergy.indices_length hw
    exact mul_le_mul (pow_le_pow_left₀ (wt_pos hp hh _).le (hc.upper w h) 2)
      (hu.area_le hΩ h) (area_nonneg _) (sq_nonneg _)
  refine (Finset.sum_le_sum hle).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

theorem Slice.source (s : Slice) (hu : Localized s.m R B u)
    (hΩ : ∀ z : Point, |z.1| ≤ R → s.Ω z = 1)
    (hw : w.length ≤ s.m) :
    |s.test w (jet 1 w u)| ≤ (s.A * (√(8*R)*B)) * s.E := by
  refine (s.test_near hw (jet_test hu.reg hu.compact hw)).trans ?_
  rw [mul_comm _ s.E]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (s.caps.upper w hw) (hu.norm_le hΩ hw) (norm₂_nonneg _) s.Apos.le) s.E₀

end GsqgSingular.EarlyEnergy
