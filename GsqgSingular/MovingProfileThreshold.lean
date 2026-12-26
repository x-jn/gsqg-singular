/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileSlices

@[expose] public section

/-!
# A single threshold sequence for the initial profiles

The estimate at order k is used only for the kth derivative.
Lower orders are recovered with their own constants by monotonicity
of the thresholds. No order-independent bound on the derivatives of
the underlying slow profile is required.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open TrialInitial (High Bounded)

def majorant (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => r 0
  | n+1 => max (majorant r n) (r (n+1))

theorem majorant_ge (r : ℕ → ℝ) (k : ℕ) : r k ≤ majorant r k := by
  cases k with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

theorem majorant_mono (r : ℕ → ℝ) : Monotone (majorant r) :=
  monotone_nat_of_le_succ (fun _ => le_max_left _ _)

theorem threshold {p : ℕ → ℝ → Prop} (h : ∀ k, ∀ᶠ l in atTop, p k l) (r : ℕ → ℝ) :
    ∃ H : ℕ → ℝ, Monotone H ∧ (∀ k, r k ≤ H k) ∧
      ∀ k, ∀ l, H k ≤ l → p k l := by
  have hh (k : ℕ) := eventually_atTop.mp (h k)
  choose s hs using hh
  let u := fun k => max (r k) (s k)
  refine ⟨majorant u,majorant_mono u,
    fun k => (le_max_left _ _).trans (majorant_ge u k),?_⟩
  intro k l hkl
  exact hs k l ((le_max_right _ _).trans ((majorant_ge u k).trans hkl))

theorem high_diagonal {H J : ℕ → ℝ} {f : Field} {l : ℝ}
    (hH : Monotone H)
    (h : ∀ k, H k ≤ l →
      ContDiff ℝ (k:ℕ) f ∧ ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ J k) :
    High l H J f := by
  intro k hk
  exact ⟨(h k hk).1,fun i hi => (h i ((hH hi).trans hk)).2⟩

theorem high_derived {H J D : ℕ → ℝ} {f : Field} {l : ℝ}
    (hH : Monotone H) (hJ : ∀ k, 2^k*(1+D k) ≤ J k)
    (h : ∀ k, H k ≤ l → Bounded k f (fun i => 2^i*(1+D k))) :
    High l H J f := by
  apply high_diagonal hH
  intro k hk
  exact ⟨(h k hk).1,fun x => ((h k hk).2 _ le_rfl x).trans (hJ k)⟩

end GsqgSingular.MovingProfile
end
