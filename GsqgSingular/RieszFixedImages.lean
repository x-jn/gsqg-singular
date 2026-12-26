/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszDistant
public import GsqgSingular.RieszMoving

@[expose] public section

/-!
# Uniform image bounds on a fixed-period continuous band
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz

variable {a k h R α L v ε : ℝ}

theorem replica_step (ha : 1 < α) (hu : α < 2) (ha' : 0 < a)
    (hk : a ≤ k) (hh : k ≤ h) (hR : h ≤ R)
    (hL : 10 < L) (hv : |v| ≤ 4) :
    |replica α L h v - replica α L k v| ≤
      (4*R/a^2)*(h-k)*replica α L (a/2) v := by
  have hq : α-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hk' := ha'.trans_le hk
  have hh' := hk'.trans_le hh
  have h₁ := replica_hasSum ha hu hk' hL v
  have h₂ := replica_hasSum ha hu hh' hL v
  have h₃ := replica_hasSum ha hu (half_pos ha') hL v
  have ht {j : ℤ} (hj : j ≠ 0) : 0 < |v+(j:ℝ)*L| :=
    (mul_pos (by linarith : 0 < L/2) (abs_pos.mpr (Int.cast_ne_zero.mpr hj))).trans_le
      (distant_separation hL hv hj)
  have hm : replica α L h v ≤ replica α L k v := by
    refine hasSum_le ?_ h₂ h₁
    intro j
    by_cases hj : j = 0
    · rw [ite_eq_left hj,ite_eq_left hj]
    rw [ite_eq_right hj,ite_eq_right hj,block,block,abs_of_pos hk',abs_of_pos hh']
    exact G_frequency_mono hq hk'.le hh (ht hj)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hm)]
  refine hasSum_le ?_ (h₁.sub h₂) (h₃.mul_left _)
  intro j
  by_cases hj : j = 0
  · simp [hj]
  simp only [ite_eq_right hj,block,abs_of_pos hk',abs_of_pos hh',abs_of_pos (half_pos ha')]
  exact G_frequency_step hq ha' hk hh hR (ht hj)

theorem fixed_exponential (ha : 0 < a) (C s : ℝ) :
    ∀ᶠ L : ℝ in atTop, C * exp (-(a*L)/16) ≤ L^(-s) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s
    (a/16) (by positivity)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds zero_lt_one)] with L hL he
  rw [rpow_neg hL.le,inv_eq_one_div,le_div_iff₀ (by positivity),mul_assoc,mul_comm (exp _),
    show -(a*L)/16 = -(a/16)*L by ring]
  exact le_of_lt he

def FixedImages (α a R L : ℝ) : Prop :=
  (∀ k, a ≤ k → ∀ v, |v| ≤ 4 → |replica α L k v| ≤ L^(-(α+3))) ∧
  (∀ k h, a ≤ k → k ≤ h → h ≤ R → ∀ v, |v| ≤ 4 →
    |replica α L h v - replica α L k v| ≤ L^(-(α+3))*(h-k))

theorem fixed_images (ha : 1 < α) (hu : α < 2) (ha' : 0 < a) (hR : 0 < R) :
    ∀ᶠ L : ℝ in atTop, FixedImages α a R L := by
  let C := tailConstant (α-1)
  filter_upwards [eventually_gt_atTop 10,eventually_ge_atTop (16/a),
    fixed_exponential ha' C (α+3),fixed_exponential ha' (4*R/a^2*C) (α+3)]
    with L hL hl h₁ h₂
  have h₀ : 16 ≤ a*L := by rw [mul_comm]; exact (div_le_iff₀ ha').mp hl
  constructor
  · intro k hk v hv
    rw [abs_of_nonneg (replica_nonneg ha hu (ha'.trans_le hk) hL v)]
    exact (replica_exp ha hu ha' (by linarith) hL h₀ hv).trans h₁
  intro k h hk hh hr v hv
  refine (replica_step ha hu ha' hk hh hr hL hv).trans ?_
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hh)
  rw [mul_assoc] at h₂
  exact (mul_le_mul_of_nonneg_left (replica_exp ha hu ha' le_rfl hL h₀ hv)
    (show 0 ≤ 4*R/a^2 by positivity)).trans h₂

theorem FixedImages.kernel (H : FixedImages α a R L) (s : Band.Scales (α-1) R ε)
    (hk : a ≤ k) {w : ℝ × ℝ} (hw : w.1 ∈ Band.I ε ∧ w.2 ∈ Band.I ε) :
    ‖imageKernel α L k 2 w‖ ≤ 2*L^(-(α+3)) := by
  obtain ⟨h₁,h₂⟩ := imageKernel_window s hw
  rw [Real.norm_eq_abs,imageKernel,show (2:ℝ)-1=1 by norm_num,one_mul,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (H.1 _ hk _ h₁) (H.1 _ hk _ h₂))

theorem FixedImages.step (H : FixedImages α a R L) (s : Band.Scales (α-1) R ε)
    (hk : a ≤ k) (hh : k ≤ h) (hr : h ≤ R) {w : ℝ × ℝ}
    (hw : w.1 ∈ Band.I ε ∧ w.2 ∈ Band.I ε) :
    ‖imageKernel α L h 2 w - imageKernel α L k 2 w‖ ≤ 2*L^(-(α+3))*(h-k) := by
  obtain ⟨h₁,h₂⟩ := imageKernel_window s hw
  rw [Real.norm_eq_abs,imageKernel,imageKernel,show (2:ℝ)-1=1 by norm_num,
    one_mul,one_mul,add_sub_add_comm,mul_assoc,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (H.2 _ _ hk hh hr _ h₁) (H.2 _ _ hk hh hr _ h₂))

end GsqgSingular.Riesz
