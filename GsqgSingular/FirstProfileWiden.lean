/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileState

@[expose] public section

/-!
# Uniformity in the period and the spectral parameter

The price of the plane kernel is fixed before choosing the period.
A separate larger price may therefore be used for the threshold in
the first-strip theorem.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open GraphLevel

variable {α L P δ f e D D' E : ℝ} {N : ℕ} {H : ℕ → ℝ}
  {φ : ℝ → ℝ} {u : ℝ → ℂ} {a : Path} {Z : Event → ℝ}

theorem GraphData.widen (hL : 0 < L) (hd : D ≤ D')
    (h : GraphData α L P δ f e D E N H φ u a Z) :
    GraphData α L P δ f e D' E N H φ u a Z := by
  have hp := (freq_pos hL).le
  have hn := mul_le_mul_of_nonneg_right hd hp
  have hh := mul_le_mul_of_nonneg_right hd (show 0 ≤ noise L from
    mul_nonneg (by positivity) hp)
  exact ⟨h.admissible,h.period,h.odd,h.equation,h.fifth,h.start,
    fun s hs x y hy => (h.size s hs x y hy).trans hn,
    fun s hs x y hy => (h.vertical s hs x y hy).trans hn,
    fun s hs x y hy => (h.temporal s hs x y hy).trans hn,
    fun s hs x y hy => (h.approximation s hs x y hy).trans hh⟩

end GsqgSingular.FirstProfile
