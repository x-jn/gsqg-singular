/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowNesting
public import GsqgSingular.OldFlowSupports
public import GsqgSingular.TrialMoving
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# The lifted path determines the central representative

The first strip needs only the vertical estimate. For later strips the
closed comparison rectangle maps to the interior of the physical cell,
so a lift of any point already in the closed cell has zero lattice shift.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MovingFrame FrameChain Scales
set_option maxRecDepth 4096

variable {p q l S K C a v b t T₀ : ℝ} {x : Point} {k : Mode} {i : ℕ} {y : Stage b}

theorem scalar_lift {r : ℝ} (h : |r| ≤ π) (k : ℤ) :
    |r| ≤ |r+2*π*k| ∧ (|r+2*π*k| < π → k = 0) := by
  by_cases hk : k = 0
  · simp [hk]
  have h₁ : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have h₂ := le_mul_of_one_le_right Real.two_pi_pos.le h₁
  have h₃ := abs_sub (r+2*π*k) r
  rw [add_sub_cancel_left,abs_mul,abs_of_pos Real.two_pi_pos] at h₃
  have ht : π ≤ |r+2*π*k| := by linarith only [h,h₂,h₃]
  exact ⟨h.trans ht,fun h' => (h'.not_ge ht).elim⟩

theorem central_lift (hx : x ∈ cell) (hk : x+lattice k ∈ interior cell) :
    x+lattice k = x := by
  rw [cell,← Icc_prod_Icc,interior_prod_eq,interior_Icc] at hk
  have h₁ := (scalar_lift (r := x.1) (abs_le.mpr ⟨hx.1.1,hx.2.1⟩) k.1).2
    (abs_lt.mpr hk.1)
  have h₂ := (scalar_lift (r := x.2) (abs_le.mpr ⟨hx.1.2,hx.2.2⟩) k.2).2
    (abs_lt.mpr hk.2)
  simp [lattice,h₁,h₂,Prod.ext_iff]

theorem Inside.initial
    (h : Inside (FirstStretch.trivialFrame T₀) v l a t (x+lattice k))
    (hx : x ∈ cell) (hv : 0 < v) (hm : Margins K C l p) (hr : Range K l p q T₀) :
    |x.2| < v/8 := by
  have hs := (scalar_lift (r := x.2) (abs_le.mpr ⟨hx.1.2,hx.2.2⟩) k.2).1
  have h₀ := (h.rectangle hm (by linarith only [hr.large])).2.trans_le hr.first_vertical
  have he : (FirstStretch.trivialFrame T₀).B v t (x+lattice k) = v⁻¹ • (x+lattice k) := by
    ext <;> simp [Frame.B,Frame.δ,FirstStretch.trivialFrame,transpose_apply,dot,J_apply,mul_add]
  rw [he,Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hv),
    inv_mul_lt_iff₀ hv] at h₀
  exact hs.trans_lt (h₀.trans_eq (by ring))

theorem Inside.small {M : ℝ → Mat} {F : Frame T₀ M}
    (h : Inside F v l a t x) (hm : Margins K C l p) (hr : Range K l p q T₀) :
    |(F.B v t x).1| < p ∧ |(F.B v t x).2| < (l^30)⁻¹ := by
  have hl : 1 < l := by linarith only [hr.large]
  obtain ⟨h₁,h₂⟩ := h.rectangle hm hl
  refine ⟨h₁.trans_le ((pow_le_pow_right₀ hl.le (by decide : 6 ≤ 201)).trans hr.room),?_⟩
  rw [← inv_pow]
  exact h₂.trans_le (pow_le_pow_of_le_one (inv_nonneg.mpr (zero_le_one.trans hl.le))
    (inv_le_one_of_one_le₀ hl.le) (by decide))

theorem Inside.central
    (h : Inside y.F (w b i) (L b (i+1)) a t (x+lattice k))
    (hx : x ∈ cell) (ht : t ∈ Icc 0 (Scales.T b))
    (hc : TrialYoung.Inside b y i t)
    (hm : Margins K C (L b (i+1)) (Q b (i+1)))
    (hr : Range K (L b (i+1)) (Q b (i+1)) q (Scales.T b)) :
    |(y.F.B (w b i) t x).1| < Q b (i+1) ∧
      |(y.F.B (w b i) t x).2| < (L b (i+1)^30)⁻¹ := by
  have hs := h.small hm hr
  have h₁ := hc ((TrialYoung.rect_mem _).mpr ⟨hs.1.le,hs.2.le⟩)
  rw [y.F.A_B (w_pos _ _) ht] at h₁
  rwa [central_lift hx h₁] at hs

end GsqgSingular.OldFlow
end
