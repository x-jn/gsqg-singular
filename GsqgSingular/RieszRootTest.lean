/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRootWidth

@[expose] public section

/-!
# A uniform quadratic residual for the shifted periodic pencil
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped RealInnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Bump Scales density kc d gap floorK D Response)

variable {α R ε a k c μ : ℝ} {φ : ℝ → ℝ} {n : ℕ}

def rootFormPrice (α a R c : ℝ) :=
  2*fixedPrice α + evenVariation (α-1) a * rootWidth α R c + 1/c

def rootInversePrice (α R c : ℝ) :=
  (2*fixedPrice α + oddVariation (α-1) R * rootWidth α R c) / c^2

theorem rootFormPrice_pos (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (ha' : 0 < a) (hc : 0 < c) : 0 < rootFormPrice α a R c := by
  have := fixedPrice_pos ha hu
  have := evenVariation_pos s ha'
  have := rootWidth_pos ha hu s hc
  unfold rootFormPrice
  positivity

theorem rootInversePrice_pos (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (hc : 0 < c) : 0 < rootInversePrice α R c := by
  have := fixedPrice_pos ha hu
  have := oddVariation_pos s
  have := rootWidth_pos ha hu s hc
  unfold rootInversePrice
  positivity

theorem FixedImages.pencil_change (H : FixedImages α a R (movingLength n k))
    (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < movingLength n k) (ha' : 0 < a) (hk : k ∈ Icc a R)
    (hb : a ≤ kc (density φ) (α-1) 0)
    (M : MovingBlock (density φ) α c n k)
    (hw : |k-kc (density φ) (α-1) 0| ≤ rootWidth α R c * rootSize α (movingLength n k) μ)
    (x : Space (density φ)) :
    |M.pencil (μ^2) x x - D (density φ) (α-1) (kc (density φ) (α-1) 0) 0 x| ≤
      rootFormPrice α a R c * rootSize α (movingLength n k) μ * ‖x‖^2 := by
  have hc := M.floor_pos
  have ht := M.inv_range (sq_nonneg μ) x
  have hv : |M.pencil (μ^2) x x - M.A x x| ≤ μ^2/c * ‖x‖^2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith only [ht.2]
  have h₁ : |M.A x x - D (density φ) (α-1) k 0 x| ≤
      2*fixedCost α (movingLength n k)*‖x‖^2 := by
    rw [M.A_eq]
    exact periodicForm_diff s p.profile (H.small ha hu s p hL hk.1) x
  have h₂ := line_change s p.profile ha' hk ⟨hb,(Band.kc_lt s p.profile le_rfl).le⟩ x
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
    (evenVariation_pos s ha').le) (sq_nonneg ‖x‖)
  refine (abs_sub_le _ (M.A x x) _).trans ((add_le_add hv ((abs_sub_le _
    (D (density φ) (α-1) k 0 x) _).trans (add_le_add h₁ (h₂.trans h₃)))).trans ?_)
  have hp := fixedPrice_pos ha hu
  have hl : 0 < movingLength n k := by linarith [pi_pos]
  unfold rootFormPrice rootSize fixedCost
  rw [div_eq_mul_inv,one_div]
  linarith only [show 0 ≤ fixedPrice α*μ^2*‖x‖^2 by positivity,
    show 0 ≤ c⁻¹*(movingLength n k)^(-(α+1))*‖x‖^2 by positivity]

theorem FixedImages.null_test (H : FixedImages α a R (movingLength n k))
    (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < movingLength n k) (ha' : 0 < a) (hk : k ∈ Icc a R)
    (hb : a ≤ kc (density φ) (α-1) 0)
    (M : MovingBlock (density φ) α c n k)
    (hc : 2*fixedCost α (movingLength n k) ≤ d (α-1)/2)
    (hat : AtRate (density φ) (periodicWeak (density φ) α (movingLength n k) k) μ)
    {v : Space (density φ)} (hv : OriginVector (density φ) (α-1) (kc (density φ) (α-1) 0) v) :
    |M.pencil (μ^2) v v| ≤
      (rootFormPrice α a R c)^2/(d (α-1)/2) * (rootSize α (movingLength n k) μ)^2 := by
  obtain ⟨A,hs,hA⟩ := Band.form_bilinear s p.profile (kc (density φ) (α-1) 0) 0 2
  have hav (x : Space (density φ)) : A v x = 0 := by
    rw [← Band.weak_eq hs hA]
    exact hv.2.2 x
  have ht := H.repair ha hu s p hL ha' hk M hc
  have hd := half_pos (Band.d_pos s.exponent)
  have hw := (H.root_width ha hu s p hL ha' hk M hc hat).1
  have hp := rootFormPrice_pos ha hu s ha' M.floor_pos
  have h₀ : 0 < movingLength n k := by linarith [pi_pos]
  have h₁ : 0 < rootSize α (movingLength n k) μ := by unfold rootSize; positivity
  obtain ⟨x,y,hx,he,_⟩ := hat
  have hgap (z : Space (density φ)) := (ht z).trans
    (add_le_add (M.inv_range (sq_nonneg μ) z).1 le_rfl)
  have hdiff (z : Space (density φ)) :
      |M.pencil (μ^2) z z - A z z| ≤
      rootFormPrice α a R c * rootSize α (movingLength n k) μ * ‖z‖^2 := by
    rw [hA]
    exact H.pencil_change ha hu s p hL ha' hk hb M hw z
  refine (null_comparison hs (M.symm _) hv.1 hav hx ((M.level _ _ _).mp he).2
    hd hgap (by positivity) hdiff).trans_eq ?_
  rw [mul_pow,mul_div_right_comm]

theorem FixedImages.inverse_test (H : FixedImages α a R (movingLength n k))
    (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < movingLength n k) (ha' : 0 < a) (hk : k ∈ Icc a R)
    (hb : a ≤ kc (density φ) (α-1) 0)
    (M : MovingBlock (density φ) α (floorK (α-1) R a/2) n k)
    (hw : |k-kc (density φ) (α-1) 0| ≤
      rootWidth α R (floorK (α-1) R a/2) * rootSize α (movingLength n k) μ)
    {v z : Space (density φ)} (hv : ‖v‖ = 1)
    (hz : Response (density φ) (α-1) (kc (density φ) (α-1) 0) 0 v z) :
    |μ^2 * (Band.Hilbert.invForm M.coercive v v - ⟪v,z⟫)| ≤
      rootInversePrice α R (floorK (α-1) R a/2) * (rootSize α (movingLength n k) μ)^2 := by
  have hs := H.inverse ha hu s p hL ha' hk ⟨hb,(Band.kc_lt s p.profile le_rfl).le⟩ M hz
  rw [hv,one_pow,mul_one] at hs
  have h₀ : 0 < movingLength n k := by linarith [pi_pos]
  have h₁ := show μ^2 ≤ rootSize α (movingLength n k) μ from
    le_add_of_nonneg_right (by positivity)
  have hp := fixedPrice_pos ha hu
  have hv' := oddVariation_pos s
  rw [abs_mul,abs_of_nonneg (sq_nonneg μ),sq (rootSize _ _ _),← mul_assoc,
    mul_comm (_ * rootSize _ _ _) (rootSize _ _ _)]
  refine mul_le_mul h₁ (hs.trans ?_) (abs_nonneg _) ((sq_nonneg μ).trans h₁)
  rw [rootInversePrice,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  unfold fixedCost
  have hh := mul_le_mul_of_nonneg_left hw hv'.le
  unfold rootSize at hh ⊢
  linarith only [hh,mul_nonneg hp.le (sq_nonneg μ)]

end GsqgSingular.Riesz
