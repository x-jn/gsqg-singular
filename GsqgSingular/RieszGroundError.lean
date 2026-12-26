/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszEdgeTaylor

@[expose] public section

/-!
# Comparing periodic and plane null forms
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped RealInnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Scales Profile Space kc Bump density gap d D)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {α q R ε b k c a L : ℝ} {φ : ℝ → ℝ}

def formPrice (α a R : ℝ) := 2*fixedPrice α + evenVariation (α-1) a * widthPrice α R

theorem formPrice_pos (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε) (ha' : 0 < a) :
    0 < formPrice α a R :=
  add_pos (mul_pos (by norm_num) (fixedPrice_pos ha hu))
    (mul_pos (evenVariation_pos s ha') (widthPrice_pos ha hu s))

theorem line_change (s : Scales q R ε) (p : Profile ε ν) (ha' : 0 < a)
    (hk : k ∈ Icc a R) (hb : b ∈ Icc a R) (x : Space ν) :
    |D ν q k 0 x - D ν q b 0 x| ≤ evenVariation q a * |k-b| * ‖x‖^2 := by
  rcases le_total b k with ht|ht
  · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    exact even_variation s p ha' hb.1 ht hk.2 x
  rw [abs_sub_comm,abs_sub_comm k b,abs_of_nonneg (sub_nonneg.mpr ht)]
  exact even_variation s p ha' hk.1 ht hb.2 x

theorem squared_small (ha : 1 < α) (hL : 1 ≤ L) :
    (L^(-(α+1)))^2 ≤ L^(-(α+3)) := by
  rw [sq,← rpow_add (zero_lt_one.trans_le hL)]
  exact rpow_le_rpow_of_exponent_le hL (by linarith)

theorem Edge.ground_error [IsProbabilityMeasure (density φ)]
    (he : Edge (density φ) α a R L c)
    (H : FixedImages α a R L) (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) (hL : 10*π < L) (ha' : 0 < a)
    (hb : a < kc (density φ) (α-1) 0)
    (hc : 2*fixedCost α L ≤ d (α-1)/2) {v : Space (density φ)}
    (hv : OriginVector (density φ) (α-1) (kc (density φ) (α-1) 0) v) :
    |periodicForm (density φ) α L c 2 v v| ≤
      (formPrice α a R)^2/(d (α-1)/2) * L^(-(α+3)) := by
  let ν := density φ
  let b := kc ν (α-1) 0
  obtain ⟨A,hs,hA⟩ := Band.form_bilinear s p.profile b 0 2
  obtain ⟨B,ht,hB,hB'⟩ := (H.small ha hu s p hL he.1.1.le).corrected_form s p.profile c 2
  have h₀ : ∀ x y, B x y = periodicForm ν α L c 2 x y := hB
  have hr : ray B = 0 := (fixedBottom_eq h₀).symm.trans he.2.1
  have hd := half_pos (Band.d_pos s.exponent)
  have hgap (x : Space ν) : d (α-1)/2 * ‖x‖^2 ≤ B x x + gap (α-1) R*⟪Band.e ν,x⟫^2 := by
    have hk := Band.D_gap s p.profile (Lp.memLp x)
      ⟨(ha'.trans he.1.1).le,he.1.2.le⟩ (le_refl 0)
    rw [Band.variance,Band.mean_space,Band.mass_space,Band.D] at hk
    linarith only [hk,(abs_le.mp (hB' x)).1,
      mul_le_mul_of_nonneg_right s.gap_large (sq_nonneg ‖x‖),
      mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x‖)]
  obtain ⟨y,hy,hby,_⟩ := ray_null (basis_nonzero ν) ht hr s.gap_pos hd hgap
  have hav (x : Space ν) : A v x = 0 := by
    rw [← Band.weak_eq hs hA]
    exact hv.2.2 x
  have hL' : 1 ≤ L := by linarith [two_le_pi]
  have hL₀ := zero_lt_one.trans_le hL'
  have hp := formPrice_pos ha hu s ha'
  have hdiff (x : Space ν) :
      |B x x - A x x| ≤ formPrice α a R * L^(-(α+1)) * ‖x‖^2 := by
    rw [hA]
    refine (abs_sub_le _ (D ν (α-1) c 0 x) _).trans ?_
    have h₁ := line_change s p.profile ha' ⟨he.1.1.le,he.1.2.le⟩
      ⟨hb.le,(Band.kc_lt s p.profile le_rfl).le⟩ x
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (he.width H ha hu s p hL ha') (evenVariation_pos s ha').le) (sq_nonneg ‖x‖)
    refine (add_le_add (hB' x) (h₁.trans h₂)).trans_eq ?_
    rw [formPrice,fixedCost]
    ring
  rw [← h₀]
  refine (null_comparison hs ht hv.1 hav hy hby hd hgap (by positivity) hdiff).trans ?_
  rw [mul_pow,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (squared_small ha hL') (by positivity)

end GsqgSingular.Riesz
