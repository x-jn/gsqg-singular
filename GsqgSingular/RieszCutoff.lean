/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszJet

@[expose] public section

/-!
# Vertical derivatives of the scaled periodic error

The horizontal cutoff takes effect only where the unit-scale horizontal
distance is at least π/8. The vertical cutoff is identically one in the
open region in which derivatives are taken. No analytic regularity of
the cutoff itself is needed here.
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace GsqgSingular.Riesz

variable {α L δ r v b : ℝ} {ρ : ℝ → ℝ}

theorem scale_plane (α : ℝ) (hδ : 0 < δ) (r v : ℝ) :
    δ^α * G α (δ*r) (δ*v) = G α r v := by
  simp only [G,GraphKernel.potential]
  rw [mul_pow,mul_pow,← mul_add,mul_rpow (sq_nonneg _) (by positivity),
    ← rpow_natCast_mul hδ.le,show (↑(2:ℕ):ℝ) * (-α/2) = -α by norm_num; ring,
    rpow_neg hδ.le]
  have hp := rpow_pos_of_pos hδ α
  field_simp

/-- The difference in (nl:E), with d = L/8. -/
def cutError (α L δ : ℝ) (ρ : ℝ → ℝ) (r v : ℝ) : ℝ :=
  δ^α * periodicGreen α (δ • (r,v)) -
    GraphKernel.cutoff ρ (L/8) α (GraphKernel.greenConstant α) r v

theorem cutError_eq (α : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) (r : ℝ) (hv : |v| < L/16) :
    cutError α L δ ρ r v =
      δ^α * (correction α (δ*r) (δ*v) +
        (1-ρ (r/(L/8))) * G α (δ*r) (δ*v)) := by
  have he : ρ (v/(L/8)) = 1 := by
    apply hρ
    rw [abs_div,abs_of_pos (by positivity : 0 < L/8),div_le_iff₀ (by positivity)]
    linarith
  unfold cutError GraphKernel.cutoff
  rw [he,mul_one,correction]
  change δ^α * periodicGreen α (δ*r,δ*v) - ρ (r/(L/8)) * G α r v = _
  rw [← scale_plane α hδ r v]
  ring

private theorem offset (hδ : 0 < δ) (hL : 0 < L) (hper : δ * L = 2*π)
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) (r : ℝ) :
    1-ρ (r/(L/8)) = 0 ∨ 1/4 ≤ |δ*r| := by
  by_cases hr : |r/(L/8)| ≤ 1/2
  · exact Or.inl (sub_eq_zero.mpr (hρ _ hr).symm)
  right
  rw [abs_div,abs_of_pos (by positivity : 0 < L/8),div_le_iff₀ (by positivity)] at hr
  rw [abs_mul,abs_of_pos hδ]
  linarith only [two_le_pi,hper,mul_le_mul_of_nonneg_left (not_le.mp hr).le hδ.le]

theorem power_offset (ha : 1 < α) (hb : α < 2) {R : ℝ} (hR : 1/4 ≤ R) (n : ℕ) :
    R ^ (-α - (n:ℝ)) ≤ 16 * 4^n := by
  have hn := Nat.cast_nonneg (α:=ℝ) n
  apply le_trans (rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1/4) hR (by linarith :
      -α - (n:ℝ) ≤ 0))
  rw [show (1:ℝ)/4 = (4:ℝ)⁻¹ by norm_num,inv_rpow (by norm_num),
    show -α - (n:ℝ) = -(α+(n:ℝ)) by ring,rpow_neg (by norm_num : (0:ℝ) ≤ 4),
    inv_inv,rpow_add (by norm_num : (0:ℝ) < 4),rpow_natCast]
  exact mul_le_mul_of_nonneg_right
    ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hb.le).trans_eq (by norm_num))
    (by positivity)

private def unitJet (α r b : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  iteratedDeriv n (correction α r) v + b * iteratedDeriv n (G α r) v

private theorem unitJet_deriv (ha : 1 < α) (hb : α < 2) (hr : |r| ≤ π) (hv : |v| < π)
    (hsep : b = 0 ∨ 1/4 ≤ |r|) (n : ℕ) :
    HasDerivAt (unitJet α r b n) (unitJet α r b (n+1) v) v := by
  have hd := correction_hasDerivAt ha hb hr hv n
  rcases hsep with rfl | hsep
  · change HasDerivAt (fun t => unitJet α r 0 n t) (unitJet α r 0 (n+1) v) v
    simpa [unitJet] using hd
  have hr' : r ≠ 0 := abs_pos.mp (by linarith)
  have hp : HasDerivAt (iteratedDeriv n (G α r)) (iteratedDeriv (n+1) (G α r) v) v := by
    rw [iteratedDeriv_succ]
    exact (GraphKernel.potential_iterated_differentiable α (GraphKernel.greenConstant α)
      n (GraphKernel.off_axis hr' v)).hasDerivAt
  exact hd.add (hp.const_mul b)

def errorConstant (α : ℝ) := correctionConstant α + 128 * GraphKernel.greenConstant α

private theorem unitJet_bound (ha : 1 < α) (hb : α < 2) (hr : |r| ≤ π) (hv : |v| < π)
    (hsep : b = 0 ∨ 1/4 ≤ |r|) (hb' : |b| ≤ 2) (n : ℕ) :
    |unitJet α r b n v| ≤ errorConstant α * 16^n * n.factorial := by
  have hc := GraphKernel.greenConstant_pos ha hb
  have hcc := correctionConstant_nonneg ha hb
  have hf : |b * iteratedDeriv n (G α r) v| ≤
      128 * GraphKernel.greenConstant α * 16^n * n.factorial := by
    rcases hsep with rfl | hsep
    · rw [zero_mul,abs_zero]
      positivity
    have hr' : r ≠ 0 := abs_pos.mp (by linarith)
    have hp := GraphKernel.vertical_bound n (zero_lt_one.trans ha) hb hc.le
      (GraphKernel.off_axis hr' v)
    have hg := power_offset ha hb (hsep.trans (GraphKernel.abs_first_le_radius r v)) n
    rw [abs_mul]
    apply le_trans (mul_le_mul hb' hp (abs_nonneg _) (by norm_num))
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg
      (by positivity : 0 ≤ 4 * GraphKernel.greenConstant α * n.factorial * 4^n))
      (by norm_num : (0:ℝ) ≤ 2))
    rw [show (16:ℝ)^n = (4:ℝ)^n * 4^n by rw [← mul_pow]; norm_num]
    exact le_of_eq (by ring)
  have hg : |iteratedDeriv n (correction α r) v| ≤ correctionConstant α * 16^n * n.factorial := by
    refine (correction_bound ha hb hr hv n).trans ?_
    gcongr
    norm_num
  unfold unitJet errorConstant
  exact (abs_add_le _ _).trans ((add_le_add hg hf).trans_eq (by ring))

private def scaledJet (α L δ r : ℝ) (ρ : ℝ → ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  δ^(α+(n:ℝ)) * unitJet α (δ*r) (1-ρ (r/(L/8))) n (δ*v)

theorem hregion (hδ : 0 < δ) (hper : δ*L = 2*π) (hr : |r| ≤ L/2) :
    |δ*r| ≤ π := by
  rw [abs_mul,abs_of_pos hδ]
  linarith only [mul_le_mul_of_nonneg_left hr hδ.le,hper]

theorem vregion (hδ : 0 < δ) (hper : δ*L = 2*π) (hv : |v| < L/16) :
    |δ*v| < π := by
  rw [abs_mul,abs_of_pos hδ]
  linarith only [mul_lt_mul_of_pos_left hv hδ,hper,pi_pos]

private theorem scaledJet_deriv (ha : 1 < α) (hb : α < 2)
    (hδ : 0 < δ) (hL : 0 < L) (hper : δ*L = 2*π)
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1)
    (hr : |r| ≤ L/2) (hv : |v| < L/16) (n : ℕ) :
    HasDerivAt (scaledJet α L δ r ρ n) (scaledJet α L δ r ρ (n+1) v) v := by
  have hd := unitJet_deriv ha hb (hregion hδ hper hr) (vregion hδ hper hv)
    (offset hδ hL hper hρ r) n
  have he := (hd.comp v ((hasDerivAt_id' v).const_mul δ)).const_mul (δ^(α+(n:ℝ)))
  rw [mul_one] at he
  unfold scaledJet
  convert he using 1
  · rfl
  rw [Nat.cast_add,Nat.cast_one,← add_assoc,rpow_add_one hδ.ne']
  ring

private theorem scaledJet_eq (ha : 1 < α) (hb : α < 2)
    (hδ : 0 < δ) (hL : 0 < L) (hper : δ*L = 2*π)
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1)
    (hr : |r| ≤ L/2) (n : ℕ) (hv : |v| < L/16) :
    iteratedDeriv n (cutError α L δ ρ r) v = scaledJet α L δ r ρ n v := by
  induction n generalizing v with
  | zero =>
    simpa [scaledJet,unitJet] using cutError_eq α hδ hL hρ r hv
  | succ n ih =>
    rw [iteratedDeriv_succ]
    apply HasDerivAt.deriv
    apply (scaledJet_deriv ha hb hδ hL hper hρ hr hv n).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hv)] with t ht
    exact ih ht

theorem cutError_hasDerivAt (ha : 1 < α) (hb : α < 2)
    (hδ : 0 < δ) (hL : 0 < L) (hper : δ*L = 2*π)
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1)
    (hr : |r| ≤ L/2) (hv : |v| < L/16) (n : ℕ) :
    HasDerivAt (iteratedDeriv n (cutError α L δ ρ r))
      (iteratedDeriv (n+1) (cutError α L δ ρ r) v) v := by
  rw [scaledJet_eq ha hb hδ hL hper hρ hr _ hv]
  apply (scaledJet_deriv ha hb hδ hL hper hρ hr hv n).congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hv)] with t ht
  exact scaledJet_eq ha hb hδ hL hper hρ hr n ht

theorem cutError_bound_delta (ha : 1 < α) (hb : α < 2)
    (hδ : 0 < δ) (hL : 0 < L) (hper : δ*L = 2*π)
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hρ' : ∀ t, |ρ t| ≤ 1)
    (hr : |r| ≤ L/2) (hv : |v| < L/16) (n : ℕ) :
    |iteratedDeriv n (cutError α L δ ρ r) v| ≤
      δ^(α+(n:ℝ)) * (errorConstant α * 16^n * n.factorial) := by
  have hB : |1-ρ (r/(L/8))| ≤ 2 :=
    (abs_sub _ _).trans (by rw [abs_one]; linarith only [hρ' (r/(L/8))])
  rw [scaledJet_eq ha hb hδ hL hper hρ hr n hv,scaledJet,abs_mul,
    abs_of_pos (rpow_pos_of_pos hδ _)]
  exact mul_le_mul_of_nonneg_left (unitJet_bound ha hb (hregion hδ hper hr)
    (vregion hδ hper hv) (offset hδ hL hper hρ r) hB n) (by positivity)

/-- Formula (nl:E) with a numerical geometric factor and a constant
depending only on α. -/
theorem cutError_bound (ha : 1 < α) (hb : α < 2)
    (hδ : 0 < δ) (hL : 64 < L) (hper : δ*L = 2*π)
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hρ' : ∀ t, |ρ t| ≤ 1)
    (hr : |r| ≤ L/2) (hv : |v| ≤ 4) (n : ℕ) :
    |iteratedDeriv n (cutError α L δ ρ r) v| ≤
      (errorConstant α * (2*π)^α) * (32*π)^n * n.factorial * L^(-α-(n:ℝ)) := by
  have hl : 0 < L := by linarith
  apply le_trans (cutError_bound_delta ha hb hδ hl hper hρ hρ' hr (v:=v) (by linarith) n)
  have he := (eq_div_iff hl.ne').mpr hper
  rw [he,div_rpow two_pi_pos.le hl.le,rpow_add two_pi_pos,rpow_natCast,
    show -α-(n:ℝ) = -(α+(n:ℝ)) by ring,rpow_neg hl.le,show 32*π = (2*π)*16 by ring,mul_pow (2*π) 16]
  exact le_of_eq (by ring)

end GsqgSingular.Riesz
