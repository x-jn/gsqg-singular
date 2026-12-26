/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyExterior

@[expose] public section

/-!
# Exterior inputs derived from geometric separation

There is one test radius per older component and one shared test
radius for the aggregated younger scalar. The label fields and their
passive transports are distinguished in the hypotheses. The result
provides exactly the five exterior inputs to passive_recovery.
-/

noncomputable section
open Set Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.GlobalEnergy
open Scales

def exteriorRadius (j : ℕ) (d : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = j then d k else d k / 4

variable {α b C c : ℝ} {j : ℕ} {d a : ℕ → ℝ} {A F : ℕ → Field}
    {q G : Field} {U : ℕ → Set Point}

theorem exterior_inputs (hu : α ≤ 2) (hb : 40 ≤ b) (hC : 0 ≤ C) (hc : 128*C ≤ c)
    (hd : ∀ k ≤ j, 0 < d k) (hsep : ∀ k < j, d j ≤ d k / 4)
    (hν : ∀ k ≤ j, factor α (a k) (d k) ≤ 4 * H b k)
    (hF : ∀ k < j, ∀ x, |F k x| ≤ a k) (hy : ∀ x, |F j x| ≤ 2 * a j)
    (hp : ∀ k < j, EqOn (A k) (fun _ => a k) (U k))
    (ho : ∀ k < j, ∀ x ∈ tsupport q ∪ tsupport G, ∀ y ∉ U k,
      d k/10 ≤ PV.radius (y-x))
    (hU : IsOpen (U j)) (he : EqOn q G (U j))
    (hA : Continuous (A j))
    (hs : ∀ x ∉ U j, ∀ y ∈ tsupport (A j), d j/4 ≤ PV.radius (y-x)) :
    let I := Finset.range (j+1)
    let ρ := exteriorRadius j d
    let μ := fun k => 64 * H b k
    (∀ k ∈ I, d j ≤ ρ k) ∧ (∀ k ∈ I, 0 ≤ μ k) ∧
    (∀ k ∈ I, ∀ x, |F k x| ≤ μ k * ρ k ^ α) ∧
    (C * ∑ k ∈ I, μ k ≤ c * H b j) ∧
    (∀ k ∈ I, ∀ x ∈ tsupport (q-G), ∀ y, PV.radius (y-x) ≤ ρ k / 4 → A k y = A k x) := by
  intro I ρ μ
  have hj := hd j le_rfl
  have hmem (k : ℕ) (hk : k ∈ I) : k = j ∨ k < j := by
    exact (Nat.le_of_lt_succ (Finset.mem_range.mp hk)).eq_or_lt
  refine ⟨?_,fun k _ => mul_nonneg (by norm_num) (H_pos _ _).le,?_,
    exterior_cost hb hC hc j,?_⟩
  · intro k hk
    rcases hmem _ hk with rfl | hlt
    · simp [ρ, exteriorRadius]
    · simpa [ρ, exteriorRadius,hlt.ne] using hsep k hlt
  · intro k hk x
    rcases hmem _ hk with hkj | hlt
    · subst k
      change |F j x| ≤ 64 * H b j * (exteriorRadius j d j)^α
      rw [exteriorRadius, ite_eq_left rfl]
      have hh := amplitude_bound hj (hν j le_rfl)
      calc
        _ ≤ 2 * a j := hy x
        _ ≤ 2 * (4 * H b j * d j ^ α) := mul_le_mul_of_nonneg_left hh zero_le_two
        _ ≤ _ := by nlinarith only [mul_pos (H_pos b j) (Real.rpow_pos_of_pos hj α)]
    · simpa only [μ, ρ, exteriorRadius, ite_eq_right hlt.ne] using
        (hF k hlt x).trans (small_radius_amplitude hu (hd k hlt.le)
          (H_pos b k).le (hν k hlt.le))
  · intro k hk x hx y hy
    rcases hmem _ hk with hkj | hlt
    · subst k
      exact younger_plateau hU he hA hj hs hx y (by simpa [ρ,exteriorRadius] using hy)
    · exact older_plateau (hd k hlt.le) (hp k hlt) (ho k hlt) hx y
        (by simpa [ρ,exteriorRadius,hlt.ne] using hy)

end GsqgSingular.GlobalEnergy
