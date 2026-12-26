/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetEarly
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# A terminal bootstrap for the squared energy

The transport estimates are needed only on subintervals on which all
later energies stay small. Working with the square avoids a division
by a vanishing energy, including at the zero terminal trace.
-/

noncomputable section
open Set Filter
open scoped Real
namespace GsqgSingular.EarlyEnergy

variable {T b L Z F : ℝ} {E : ℝ → ℝ}

theorem terminal_barrier (hE : ContinuousOn E (Icc 0 T))
    (hF : 0 ≤ F) (hT : E T + T * F < b)
    (hd : ∀ t ∈ Ioo 0 T, (∀ s ∈ Icc t T, E s < b) →
      ∃ D, HasDerivAt E D t ∧ -D ≤ F) :
    ∀ t ∈ Icc 0 T, E t < b := by
  intro t ht
  by_contra! h
  let Y := {x ∈ Icc 0 T | b ≤ E x}
  have hy : IsClosed Y := isClosed_Icc.isClosed_le continuousOn_const hE
  have hc : IsCompact Y := isCompact_Icc.of_isClosed_subset hy (fun _ hx => hx.1)
  obtain ⟨r,hr⟩ := hc.exists_isGreatest ⟨t,ht,h⟩
  have hr₀ : 0 ≤ r := hr.1.1.1
  have hr₁ : r ≤ T := hr.1.1.2
  let G := fun u => E u + u * F
  have hlo (x : ℝ) (hx : x ∈ interior (Icc r T)) :
      ∃ D, HasDerivAt G D x ∧ 0 ≤ D := by
    rw [interior_Icc] at hx
    obtain ⟨D,hxD,hD⟩ := hd x ⟨hr₀.trans_lt hx.1, hx.2⟩ (by
      intro s hs
      exact lt_of_not_ge fun he => (not_le_of_gt (hx.1.trans_le hs.1))
        (hr.2 (show s ∈ Y from ⟨⟨(hr₀.trans hx.1.le).trans hs.1,hs.2⟩,he⟩)))
    refine ⟨_,hxD.add ((hasDerivAt_id' x).mul_const F),?_⟩
    linarith
  have hg : MonotoneOn G (Icc r T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((hE.mono (Icc_subset_Icc_left hr₀)).add (continuousOn_id.mul continuousOn_const))
    · intro x hx
      obtain ⟨_,hD,_⟩ := hlo x hx
      exact hD.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨_,hD,h₀⟩ := hlo x hx
      change 0 ≤ deriv G x
      rwa [hD.deriv]
  have hu := hg (left_mem_Icc.mpr hr₁) (right_mem_Icc.mpr hr₁) hr₁
  unfold G at hu
  linarith only [hu, hT, (show b ≤ E r from hr.1.2), mul_nonneg hr₀ hF]

/-- Majorant for -∂ₜ(E²) when E≤2b. -/
def slopeCap (b L Z F : ℝ) := 2 * ((L + Z * (2*b)) * (2*b) + F) * (2*b)

theorem terminal_small (hE : ContinuousOn E (Icc 0 T))
    (hb : 0 < b) (hL : 0 ≤ L) (hZ : 0 ≤ Z) (hF : 0 ≤ F)
    (hT : E T ≤ b^2) (hc : T * slopeCap b L Z F < 3 * b^2)
    (hd : ∀ t ∈ Ioo 0 T, (∀ s ∈ Icc t T, √(E s) < 2*b) →
      ∃ D, HasDerivAt E D t ∧
        -D ≤ 2 * ((L + Z * √(E t)) * √(E t) + F) * √(E t)) :
    ∀ t ∈ Icc 0 T, √(E t) < 2*b := by
  have hB : ∀ x : ℝ, x < (2*b)^2 → √x < 2*b := fun x hx =>
    (Real.sqrt_lt' (by positivity)).mpr hx
  have hh : E T + T * slopeCap b L Z F < (2*b)^2 := by
    nlinarith only [hT,hc]
  intro t ht
  refine hB _ (terminal_barrier hE (by unfold slopeCap; positivity) hh ?_ t ht)
  intro r hr h
  obtain ⟨D,hD,hu⟩ := hd r hr (fun x hx => hB _ (h x hx))
  have hrb := (hB _ (h r (left_mem_Icc.mpr hr.2.le))).le
  have hn := Real.sqrt_nonneg (E r)
  refine ⟨D,hD,hu.trans ?_⟩
  unfold slopeCap
  gcongr

theorem cap_budget (hb : 0 < b)
    (hL : T * L ≤ 1/8) (hZ : T * Z * b ≤ 1/32)
    (hF : T * F ≤ b/4) :
    T * slopeCap b L Z F < 3 * b^2 := by
  have h₁ := mul_le_mul_of_nonneg_right hL (sq_nonneg b)
  have h₂ := mul_le_mul_of_nonneg_right hZ (sq_nonneg b)
  have h₃ := mul_le_mul_of_nonneg_right hF hb.le
  unfold slopeCap
  nlinarith only [h₁,h₂,h₃,sq_pos_of_pos hb]

end GsqgSingular.EarlyEnergy
