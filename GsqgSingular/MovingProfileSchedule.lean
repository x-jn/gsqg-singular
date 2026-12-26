/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileTrialRows
public import GsqgSingular.TrialChoiceParameters
public import GsqgSingular.FirstProfileBasis

@[expose] public section

/-!
# Choice of constants before the trial

The spectral jet bound and positivity precede the strain and clock
window. The mass exponent precedes the exterior projection. The jet
budgets and the order-dependent thresholds are chosen only after
the bound on that projection is fixed.
-/

noncomputable section
open Set Filter
namespace GsqgSingular.MovingProfile

open EarlyEnergy (Parameters)
open TrialChoice (params)
open FirstProfile (bottom_pos interval)

variable {α R e : ℝ} {φ : ℝ → ℝ}

def PreparedRows (a : Parameters) (c C' τ β e κ K : ℝ) (φ : ℝ → ℝ) (l m : ℕ) : Prop :=
  ∀ C₀ : ℝ, 1 ≤ C₀ → ∃ (A Dg : ℝ) (D V r : ℕ → ℝ),
    1 ≤ Dg ∧ Profiles a c C' C₀ τ β e κ K A Dg φ l m D V r

def Schedule (ha : 1 < α) (hu : α < 2) (s : Band.Scales (α-1) R e)
    (h : Band.Bump e φ) (κ K : ℝ) : Prop :=
  ∀ (c C τ C' : ℝ) (hc : 0 < c), c ≤ 1 → ∀ hC : 1 ≤ C,
    0 < τ → τ ≤ 1 → C ≤ C' →
    ∃ (β : ℝ) (l m : ℕ) (hl : 1 ≤ l) (V₀ D₀ : ℝ) (hD : 1 ≤ D₀),
      493 ≤ β ∧ β+6 ≤ (l:ℝ) ∧ 8 ≤ m ∧
      PreparedRows (params ha hu hc hC (bottom_pos s h) (interval s h) l hl V₀ D₀ hD)
        c C' τ β e κ K φ l m

def ScheduleAll (ha : 1 < α) (hu : α < 2) (s : Band.Scales (α-1) R e)
    (h : Band.Bump e φ) : Prop :=
  ∀ κ₁ : ℝ, 0 < κ₁ → ∃ κ K : ℝ, 0 < κ ∧ κ ≤ κ₁ ∧ 0 ≤ K ∧ Schedule ha hu s h κ K

end GsqgSingular.MovingProfile
end
