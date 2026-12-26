/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetMotion

@[expose] public section

/-!
# A clock for every frequency in the tuned band

The positive lower frequency bound is the one for the terminal
pencil. The physical motion is independent of the carrier degree.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter StripTimes Set MeasureTheory
open Hyperplane (Tuned)
open LateGraph (Motion)
open TimeChange (speed physical)
open TimeChange.Triangular (frame)
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

variable {α ε R c : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (Band.density φ)]

theorem tuned_motion (s : Band.Scales (α-1) R ε) (hφ : Band.Bump ε φ)
    (hc : c ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ l : ℝ in atTop, ∀ {μ ω : ℝ}, Tuned (Band.density φ) (α-1) R μ ω →
      ∃ A : Motion (nextScale l) (2*exponent α+3), A.f = ω ∧ A.c₀ = c := by
  have ha : 0 < α := by linarith only [s.exponent.1]
  have hu : α < 2 := by linarith only [s.exponent.2]
  let δ := 3/4 * Band.kc (Band.density φ) (α-1) 0
  have hδ : 0 < δ :=
    mul_pos (by norm_num) (Band.kc_pos s hφ.profile le_rfl (Band.Bstar_pos s hφ.profile))
  have hU := Band.kc_lt s hφ.profile le_rfl
  have hδ' : δ ≤ R := by
    have hk := Band.kc_pos s hφ.profile le_rfl (Band.Bstar_pos s hφ.profile)
    unfold δ
    linarith only [hk,hU]
  have ht := TimeChange.Triangular.clock_exists ha hu (le_refl (exponent α)) hδ hδ' hc.1
  filter_upwards [ht,tendsto_next.eventually_ge_atTop 1] with l h hL
  intro μ ω hω
  obtain ⟨a,_,_,_,_,hh⟩ := h ω ⟨hω.lower,hω.upper.trans hU.le⟩
  let v := speed α (q l) (l^40) (frame l).g
  let A : Motion (nextScale l) (2*exponent α+3) := {
    s := TimeChange.clock (l^40) v a
    c₀ := c
    f := ω
    lam := TimeChange.freq ω (l^40) (frame l).g ∘ physical a (l^40) v
    B := (fun t => 1 / v t) ∘ physical a (l^40) v
    large := hL
    rate := hc
    freq := hδ.trans_le hω.lower
    law := hh.coefficients }
  exact ⟨A,rfl,rfl⟩

end GsqgSingular.PacketBudget
