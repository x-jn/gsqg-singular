/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileMatrix

@[expose] public section

/-!
# The error in the first pair

The extra inverse power in the carrier remainder absorbs any fixed
constant from its construction. We retain the coefficient one in
front of the final error in the first-strip estimate.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Filter
open scoped Topology

variable {L A B C : ℝ}

theorem carrier_scale (hL : 0 < L) :
    L^2 * FirstStretch.freq L ^ 2 = L⁻¹ * noise L := by
  unfold noise FirstStretch.freq
  field_simp

theorem carrier_small (hL : 0 < L) (hC : C ≤ L) :
    C * L^2 * FirstStretch.freq L ^ 2 ≤ noise L := by
  rw [mul_assoc,carrier_scale hL,← mul_assoc]
  have hn : 0 ≤ noise L := by unfold noise FirstStretch.freq; positivity
  exact mul_le_of_le_one_left hn ((mul_inv_le_iff₀ hL).mpr (by simpa using hC))

theorem pair_error {E : Type*} [NormedAddCommGroup E] {w v z : E}
    (hL : 0 < L) (hc : A+B ≤ L)
    (hw : ‖w-v‖ ≤ A * L^2 * FirstStretch.freq L ^ 2)
    (hz : ‖z‖ ≤ B * L^2 * FirstStretch.freq L ^ 2) :
    ‖(w+z)-v‖ ≤ noise L := by
  rw [add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add hw hz).trans ?_)
  rw [← add_mul,← add_mul]
  exact carrier_small hL hc

theorem strip_error {E : Type*} [NormedAddCommGroup E] {w v z g : E}
    (hL : 1 ≤ L) (hc : 1 ≤ C) (hA : A+1 ≤ C)
    (hv : ‖v‖ ≤ A * FirstStretch.freq L) (hg : ‖g‖ ≤ C * FirstStretch.freq L)
    (herr : ‖(w+z)-v‖ ≤ noise L) :
    ‖w+z‖ ≤ C * FirstStretch.freq L ∧ ‖g‖ ≤ C * FirstStretch.freq L ∧
    ‖(w+z)-v‖ ≤ C * noise L := by
  obtain ⟨hn,hn',_⟩ := noise_bounds hL
  refine ⟨?_,hg,herr.trans (le_mul_of_one_le_left hn.le hc)⟩
  have hp := (freq_pos (zero_lt_one.trans_le hL)).le
  calc
    _ ≤ ‖(w+z)-v‖ + ‖v‖ := norm_le_norm_sub_add _ _
    _ ≤ FirstStretch.freq L + A * FirstStretch.freq L := add_le_add (herr.trans hn') hv
    _ = (A+1) * FirstStretch.freq L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hA hp

theorem eventual_strip_small (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, C * FirstStretch.freq L ≤ 1/32 := by
  have hh := freq_limit.const_mul C
  rw [mul_zero] at hh
  exact hh.eventually (ge_mem_nhds (by norm_num))

end GsqgSingular.FirstProfile
