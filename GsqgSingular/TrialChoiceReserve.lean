/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphBounds
public import GsqgSingular.TrialChoiceParameters
public import GsqgSingular.LateProfileTraces
public import GsqgSingular.FirstProfileBasis

@[expose] public section

/-! # Uniform constants for the early evolution and the later trace -/

noncomputable section
namespace GsqgSingular.TrialChoice

open FirstProfile (bottom threshold bottom_pos interval)
open EarlyEnergy (Parameters order)
open LateProfile.Initial (joiningExponent)
open SlowGraph (Profile)

variable {α e R c C : ℝ} {φ : ℝ → ℝ}

def reserve (P : Profile α e 15) (k : ℕ) : ℝ := P.levelBound (order k+1+1)
def powers (A : ℕ → ℝ) (k : ℕ) : ℝ := joiningExponent (A k) (order k)

def slowProfile (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (h : Band.Bump e φ) : Profile α e 15 :=
  Profile.tapered h ha hu s.pos s.thin (by decide)

def fixedParams (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (h : Band.Bump e φ)
    (hc : 0 < c) (hC : 1 ≤ C) (A : ℕ → ℝ) : Parameters :=
  params ha hu hc hC (bottom_pos s h) (interval s h) 520 (by decide)
    (powers A 8) (max 1 (reserve (slowProfile ha hu s h) 8)) (le_max_left _ _)

theorem reserves (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (h : Band.Bump e φ)
    (hc : 0 < c) (hC : 1 ≤ C) (A : ℕ → ℝ) :
    let P := slowProfile ha hu s h
    let a := fixedParams ha hu s h hc hC A
    (a.tune 8).m + 1 + 1 + 1 ≤ 15 ∧
    P.levelBound ((a.tune 8).m+1+1) ≤ a.D ∧
    joiningExponent (A 8) (a.tune 8).m ≤ a.V ∧
    a.C = (520:ℕ) ∧ 500+6 ≤ a.C ∧ 2003+4*a.C ≤ a.B ∧ 3 ≤ a.V := by
  exact ⟨by norm_num [EarlyEnergy.Parameters.tune,order],le_max_right _ _,le_max_right _ _,rfl,
    by change (500:ℝ)+6 ≤ ((520:ℕ):ℝ); norm_num,le_rfl,le_max_left _ _⟩

end GsqgSingular.TrialChoice
