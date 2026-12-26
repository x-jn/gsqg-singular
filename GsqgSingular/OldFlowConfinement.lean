/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowOrigin
public import GsqgSingular.OldFlowBox

@[expose] public section

/-!
# A single confinement theorem for all path prefixes

The switch time may be zero. The early bound also holds at the switch,
including jump endpoints. All spreads of the same total cost over open
pieces and jumps satisfy the same estimate.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MeasureTheory MovingFrame

variable {U V : Velocity} {k e f : ℝ → ℝ} {a b T B E R D w t L H W C G i m : ℝ}
    {x y : Point} {M : ℝ → Mat} (F : Frame T M)

/-- The starting cost, jump costs and integrated costs share one allowance. -/
theorem early_confinement
    (ha : 0 ≤ a) (haT : a ≤ T) (hm : ContinuousOn M (Icc 0 T))
    (hz : EarlyZone (normalized F V) (fun r => k r / F.g r ^ 2)
      F.g (fun r => chi (M r) (F.e r)) 0 a B E (4*D) R)
    (hg : ∀ r ∈ Icc 0 a, F.g r ≤ G)
    (hs : shearCost B a * (a*(E*R) + 4*D*C) < R) (hl : 2*G^2*R ≤ L)
    (h : Reach V k 0 x t y m) (ht : t ≤ a) (hi : 0 ≤ i)
    (hx : normE x ≤ k 0*i) (hc : i+m ≤ C) : |y.1| + |y.2| ≤ L := by
  have hu := h.time
  have h₀ : 0 ≤ 4*D := hz.charge
  have hk := hz.small 0 (left_mem_Icc.mpr ha)
  rw [F.g_zero,one_pow,div_one] at hk
  have hn := h.normalized F le_rfl (ht.trans haT) hm
  rw [F.g_zero,one_pow,inv_one,one_smul] at hn
  have hstart : Envelope F.g 0 a B 0 (4*D*i) x := Envelope.start
    (fun _ hr => hz.squared _ _ le_rfl hr.1 hr.2)
    ((norm_le_normE _).trans (hx.trans (mul_le_mul_of_nonneg_right hk hi))) B
  have he := mul_nonneg hz.residual hz.width
  have hcost : 0 ≤ shearCost B a := by
    have hb := hz.upper
    unfold shearCost
    positivity
  have ht' : t ∈ Icc 0 a := ⟨hu,ht⟩
  have hs' : shearCost B (a-0) * (4*D*i + ((t-0)*(E*R)+4*D*m)) < R := by
    rw [sub_zero,sub_zero]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hcost) hs
    linarith only [mul_le_mul_of_nonneg_left hc h₀,mul_le_mul_of_nonneg_right ht he]
  have he' := hz.propagate hn le_rfl ht (mul_nonneg h₀ hi) hstart hs'
  have hp := hz.positive _ ht'
  have hb := (he'.bound ht' hp hz.upper
    (add_nonneg (mul_nonneg h₀ hi) (add_nonneg (mul_nonneg (sub_nonneg.mpr hu) he)
      (mul_nonneg h₀ h.nonneg)))).trans_lt hs'
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos hp 2)),
    inv_mul_lt_iff₀ (pow_pos hp 2)] at hb
  have hy := hb.le.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hp.le (hg _ ht') 2) hz.width)
  have h₁ : |y.1| ≤ G^2*R := (norm_fst_le y).trans hy
  have h₂ : |y.2| ≤ G^2*R := (norm_snd_le y).trans hy
  linarith only [h₁,h₂,hl]

theorem late_confinement (hz : LateZone V k e f a b H W D)
    (h₁ : L + (∫ r in a..b, e r) + D*C < H)
    (h₂ : L + (∫ r in a..b, f r) + D*C < W)
    (h : Reach V k a x t y m) (ht : t ≤ b)
    (hx : |x.1| + |x.2| ≤ L) (hc : m ≤ C) : |y.1| < H ∧ |y.2| < W := by
  have hm := mul_le_mul_of_nonneg_left hc hz.charge
  have hh : |x.1| + (∫ r in a..t, e r) + D*m < H := by
    linarith only [hx,h₁,hm,abs_nonneg x.2,hz.horizontal.part le_rfl h.time ht]
  have hv : |x.2| + (∫ r in a..t, f r) + D*m < W := by
    linarith only [hx,h₂,hm,abs_nonneg x.1,hz.vertical.part le_rfl h.time ht]
  obtain ⟨hy,hy'⟩ := hz.propagate h le_rfl ht hh hv
  exact ⟨hy.trans_lt hh,hy'.trans_lt hv⟩

/-- The conclusion for any prefix in physical variables, after applying
the physical inverse frame exactly once. -/
theorem confinement
    (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (hw : 0 < w) (hm : ContinuousOn M (Icc 0 T))
    (hz : EarlyZone (normalized F (moving F w U)) (fun r => k r / F.δ w r / F.g r ^ 2)
      F.g (fun r => chi (M r) (F.e r)) 0 a B E (4*D) R)
    (hlate : LateZone (moving F w U) (fun r => k r / F.δ w r) e f a b H W D)
    (hg : ∀ r ∈ Icc 0 a, F.g r ≤ G)
    (hs : shearCost B a * (a*(E*R) + 4*D*C) < R) (hl : 2*G^2*R ≤ L)
    (h₁ : L + (∫ r in a..b, e r) + D*C < H)
    (h₂ : L + (∫ r in a..b, f r) + D*C < W)
    (h : Reach U k 0 x t y m) (ht : t ≤ b)
    (hi : 0 ≤ i) (hx : normE x ≤ k 0*i) (hc : i+m ≤ C) :
    (t ≤ a → |(F.B w t y).1| + |(F.B w t y).2| ≤ L) ∧
    (a ≤ t → |(F.B w t y).1| < H ∧ |(F.B w t y).2| < W) := by
  have hp := h.moving F le_rfl (ht.trans hbT) hw hm
  have h₀ := left_mem_Icc.mpr (ha.trans (hab.trans hbT))
  have hx' : normE (F.B w 0 x) ≤ k 0 / F.δ w 0 * i := by
    rw [normE_B F hw h₀,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hx (F.δ_pos hw h₀).le
  constructor
  · intro hta
    exact early_confinement F ha (hab.trans hbT) hm hz hg hs hl hp hta hi hx' hc
  · intro hat
    obtain ⟨z,m₁,m₂,hp₁,hp₂,he⟩ := hp.split ⟨ha,hat⟩
    have hz' := early_confinement F ha (hab.trans hbT) hm hz hg hs hl hp₁ le_rfl hi hx'
      (by linarith only [hc,he,hp₂.nonneg])
    exact late_confinement hlate h₁ h₂ hp₂ ht hz' (by linarith only [hc,he,hp₁.nonneg,hi])

end GsqgSingular.OldFlow
end
