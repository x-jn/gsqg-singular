/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepLinear

@[expose] public section

/-!
# The geometric choice determines the signed family

In particular the high-frequency initial vanishing and odd symmetry
of the response follow without additional conditions on the output.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales density)

variable {α ε R s δ L f D : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    [IsProbabilityMeasure (density φ)]
    {w : StripProfile α ε φ} {σ : Scales (α-1) R ε}
    {S : Schedule s 0 δ} {U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)}
    {Y : ℝ → Graph (density φ)} {F F' : Family ε M s}

theorem SelectedAt.eq_signed (h : SelectedAt w σ S U Y L f D F) :
    F = signed (fun k _ => F k) := by
  funext k N
  rcases lt_trichotomy k 0 with hk|hk|hk
  · rw [signed_neg _ hk]
    exact h.reflection k N
  · subst k; rw [signed_zero,h.2.2.2]
  · rw [signed_pos _ hk]

theorem SelectedAt.unique (h : SelectedAt w σ S U Y L f D F)
    (h' : SelectedAt w σ S U Y L f D F') (hs : s ≤ 0) : F = F' := by
  have hp : (fun k _ => F k : PositiveFamily ε M s) = (fun k _ => F' k) := by
    funext k hk N
    exact (h.1 k N).unique hs (h'.1 k N) ((h.2.1 k hk N).same (h'.2.1 k hk N))
  exact h.eq_signed.trans ((congrArg signed hp).trans h'.eq_signed.symm)

theorem SelectedAt.odd (h : SelectedAt w σ S U Y L f D F) (hs : s ≤ 0)
    (k : ℝ) (N : Course ε M s) (hN : EvenPotential N) : OddCoefficient (F k N) := by
  rw [h.eq_signed]
  exact signed_odd (fun j _ => F j) (fun j hj X hx =>
    response_odd w σ hs hj.le (h.1 j X) hx ((h.2.1 j hj X).odd hx)) k N hN

theorem SelectedAt.high (h : SelectedAt w σ S U Y L f D F) (k : ℝ)
    (N : Course ε M s) (hk : 7/2 < |k|) : extend (F k N) s = 0 := by
  rw [h.eq_signed]
  exact signed_high (fun j _ => F j) (fun j hj X => (h.2.1 j hj X).1) k N hk

end GsqgSingular.WeightedStep

