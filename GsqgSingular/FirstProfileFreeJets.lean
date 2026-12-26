/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileFreeUnit

@[expose] public section

/-!
# Polynomial bounds versus exponential stretching

The initial scalar has only polynomially large derivatives at every
fixed order. The same estimates hold on the full interval up to order
five. Thus the growth is measured against physical regularity and
does not result merely from an unconstrained choice of frequency.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter Scales FirstScale
open scoped Real ContDiff

variable {α δ f b M γ H F : ℝ} {g : Path}
  {v : FrameChain.WaveBounds} {J : ℕ → ℝ}

def capOrder (M : ℝ) (J : ℕ → ℝ) (n : ℕ) := max 1 (max M (J n))

theorem capOrder_pos (M : ℝ) (J : ℕ → ℝ) (n : ℕ) : 0 < capOrder M J n :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem State.centered_jets (hδ : 0 < δ) (hd : δ ≤ 1) (Q : State α b δ f γ M v J 0 g)
    {t : ℝ} (ht : t ∈ Icc 0 (T b)) {n : ℕ} (hn : t = 0 ∨ n ≤ 5) (x : Point) :
    ‖iteratedFDeriv ℝ n (centeredPath α δ g t) x‖ ≤ δ^α * (capOrder M J n / δ^n) := by
  have hp : 0 < δ^α := Real.rpow_pos_of_pos hδ _
  rcases Nat.eq_zero_or_pos n with h | h
  · subst n
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,div_one]
    exact (Q.centered_size hδ ht x).trans
      (le_mul_of_one_le_right hp.le (le_max_left _ _))
  have hb : δ^n * ‖iteratedFDeriv ℝ n (g t) x‖ ≤ capOrder M J n := by
    rcases hn with rfl | hn'
    · exact (Q.start n x).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (Q.fifth t ht n hn' x).trans ((le_max_left _ _).trans (le_max_right _ _))
  unfold centeredPath
  rw [iteratedFDeriv_sub_const_apply h,
    iteratedFDeriv_const_smul_apply
      (((Q.regular t ht).1.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞)).contDiffAt),
    norm_smul,Real.norm_of_nonneg hp.le]
  exact mul_le_mul_of_nonneg_left (remove_scale hδ hd le_rfl hb) hp.le

theorem width_lower (ha : 1 < α) (hu : α < 2) (hl : 2 ≤ L b 0)
    (hF : 0 < F) (hf : F ≤ f) :
    (width α (L b 0) f)⁻¹ ≤ L b 0 ^ countExponent α / F := by
  have hw := waveCount_bounds (zero_lt_one.trans ha) hu hl
  rw [width,inv_div]
  exact div_le_div₀ (Real.rpow_pos_of_pos (L_pos b 0) _).le hw.2.2 hF hf


def jetPrice (α F H M : ℝ) (J : ℕ → ℝ) (n : ℕ) :=
  H^(α-1) * capOrder M J n / F^n

theorem State.unit_jets (ha : 1 < α) (hu : α < 2) (hF : 0 < F) (hf : F ≤ f) (hh : f ≤ H)
    (hδ : 0 < δ) (hd : δ ≤ 1) (he : δ = width α (L b 0) f) (hl : 2 ≤ L b 0)
    (Q : State α b δ f γ M v J 0 g) {t : ℝ} (ht : t ∈ Icc 0 1) {n : ℕ}
    (hn : t = 0 ∨ n ≤ 5) (x : Point) :
    ‖iteratedFDeriv ℝ n (T b • centeredPath α δ g (T b*t)) x‖ ≤
      jetPrice α F H M J n / L b 0 * (L b 0 ^ countExponent α)^n := by
  have ht' : T b * t ∈ Icc 0 (T b) := unit_maps (T_pos b) ht
  have hr : ContDiff ℝ ∞ (centeredPath α δ g (T b*t)) :=
    (((Q.regular _ ht').1.const_smul (δ^α)).sub contDiff_const)
  rw [iteratedFDeriv_const_smul_apply
    ((hr.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞)).contDiffAt),
    norm_smul,Real.norm_of_nonneg (T_pos b).le]
  have hn' : T b * t = 0 ∨ n ≤ 5 := hn.imp_left (fun h => by rw [h,mul_zero])
  refine (mul_le_mul_of_nonneg_left (Q.centered_jets hδ hd ht' hn' x) (T_pos b).le).trans ?_
  have hp := hF.trans_le hf
  have hM := capOrder_pos M J n
  have hH := hp.trans_le hh
  have hl' : T b * δ^α ≤ H^(α-1)/L b 0 := by
    rw [he]
    refine le_trans ?_ (period_small ha hp hh (one_le_two.trans hl))
    rw [← he]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hδ hd (by linarith)) (T_pos b).le
  have hs : δ⁻¹ ≤ L b 0 ^ countExponent α / F := by
    rw [he]
    exact width_lower ha hu hl hF hf
  conv_lhs => rw [← mul_assoc,div_eq_mul_inv,← inv_pow]
  have hid : (H^(α-1)/L b 0) * (capOrder M J n * (L b 0 ^ countExponent α / F)^n) =
      jetPrice α F H M J n / L b 0 * (L b 0 ^ countExponent α)^n := by
    rw [jetPrice,div_pow]
    ring
  exact (mul_le_mul hl' (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) hs n) hM.le) (by positivity)
    (div_nonneg (Real.rpow_pos_of_pos hH _).le (L_pos b 0).le)).trans_eq hid


/-- The same pair of extrema persists on two entire horizontal strips
for the full unit interval. The band around zero is flat at the maximum. -/
def FlatStrip (δ : ℝ) (θ : Path) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧ ∃ a b : ℝ, a < b ∧ ∀ t ∈ Icc (0:ℝ) 1,
    Function.Even (θ t) ∧ ∀ x : Point, θ t x ∈ Icc a b ∧
    (|x.2| ≤ 17/20 * δ → θ t x = b) ∧
    (23/20 * δ ≤ |x.2| → |x.2| ≤ π → θ t x = a)

theorem State.flat_unit (hδ : 0 < δ) (hd : δ ≤ 1) (Q : State α b δ f γ M v J 0 g) :
    FlatStrip δ (fun t => T b • centeredPath α δ g (T b*t)) := by
  let m := mean (δ^α • g 0)
  have hp : 0 < δ^α := Real.rpow_pos_of_pos hδ _
  have hT := T_pos b
  refine ⟨hδ,hd,T b * (0-m),T b * (δ^α-m),
    mul_lt_mul_of_pos_left (sub_lt_sub_right hp m) hT,?_⟩
  intro t ht
  have hs := unit_maps hT ht
  constructor
  · intro x
    change T b * (δ^α * g (T b*t) (-x) - m) = T b * (δ^α * g (T b*t) x - m)
    rw [Q.even _ hs x]
  intro x
  change T b * (δ^α * g (T b*t) x - m) ∈ Icc _ _ ∧
    (_ → T b * (δ^α * g (T b*t) x - m) = _) ∧
    (_ → _ → T b * (δ^α * g (T b*t) x - m) = _)
  obtain ⟨h₀,h₁⟩ := Q.range _ hs x
  refine ⟨⟨mul_le_mul_of_nonneg_left
    (sub_le_sub_right (mul_nonneg hp.le h₀) m) hT.le, mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_of_le_one_right hp.le h₁) m) hT.le⟩,?_,?_⟩
  · intro hx
    rw [Q.plateau _ hs x hx,mul_one]
  · intro hx hx'
    rw [Q.outside _ hs x hx hx',mul_zero]

end GsqgSingular.FirstProfile
