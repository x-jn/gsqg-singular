/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphCost

@[expose] public section

/-!
# Cutoff constants chosen before the packet budget

The uniform version places the moment costs and Gevrey exponent
before all choices of scale family, cap and horizontal radius.
Only the threshold depends on these choices.
-/

noncomputable section
open Real Filter
namespace GsqgSingular.LateGraph
open PacketBudget

theorem pk_cut_uniform :
    ∃ (B : ℕ → ℝ) (c : ℝ), (∀ a, 0 < B a) ∧ 0 < c ∧
      ∀ {α H C ρ : ℝ}, 1 < α → α < 2 → 0 ≤ H → 0 ≤ C → 0 < ρ →
      ∀ᶠ l : ℝ in atTop, ∀ (a i : ℕ), i ≤ rounds (mass C l) →
        CutBound (grid H l) (radius α 30 l) i a (cap C l) ρ (B a) c := by
  obtain ⟨A,c,hA,hc,h⟩ := etaCoeff_decay
  let B := fun a => 16 * A * (momentCost a (c/2) + momentCost a (c/4))
  have hp (a : ℕ) : 0 < momentCost a (c/2) := moment_pos _ (by positivity)
  have hq (a : ℕ) : 0 < momentCost a (c/4) := moment_pos _ (by positivity)
  refine ⟨B,c/8,fun a => by unfold B; have := hp a; have := hq a; positivity,by positivity,?_⟩
  intro α H C ρ ha hu hH hC hρ
  filter_upwards [cell_step ha hu hH hC,cutoff_lattice ha hu hH hC hc hρ]
    with l hstep hl a i hi
  let G := grid H l
  let Δ := radius α 30 l
  let M := (i:ℝ)+2
  let K := cap C l
  have hΔ : 0 < Δ := radius_pos _ _ _
  have hfit : Fits G Δ i := fits_of_step hΔ (hstep.2 i hi).1
  have hw := cost_ray (K := K) (ρ := ρ) (a := a) hΔ (h G hΔ i hfit)
  obtain ⟨hs,hs',ht,ht',hr,hr'⟩ := hl a i hi
  have h₁ := signed_sum hs hs' hA.le (fun j => windowCost_nonneg G a K ρ (etaCoeff G Δ i) j) hw
  have h₂ := signed_sum (g := derivativeCost G a K ρ (etaCoeff G Δ i))
    ht ht' hA.le (fun j => mul_nonneg (abs_nonneg _) (windowCost_nonneg ..)) (fun j => by
      change _ ≤ A * (j.natAbs * (Δ/G.N) / Δ *
        cutoffRay a K ρ c Δ M (Δ/G.N) j.natAbs)
      rw [freq_step G hΔ, mul_left_comm A]
      exact mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _))
  have h₃ := signed_sum (g := highCost G a K ρ (etaCoeff G Δ i)) hr hr' hA.le
    (fun j => by unfold highCost; split; exact windowCost_nonneg ..; exact le_rfl)
    (fun j => by
      change _ ≤ A * highCutoff a K ρ c Δ M (Δ/G.N) j.natAbs
      rw [highCost,highCutoff,freq_step G hΔ]
      split
      · exact hw j
      · rw [mul_zero])
  have hM : 0 ≤ log M := Real.log_nonneg (by unfold M; linarith [Nat.cast_nonneg (α := ℝ) i])
  have hb : 2*A*(8*momentCost a (c/2)) ≤ B a := by
    unfold B
    linarith only [mul_pos hA (hq a)]
  have hb' : 2*A*(8*momentCost a (c/4)) ≤ B a := by
    unfold B
    linarith only [mul_pos hA (hp a)]
  have hb'' : 2*A*(momentCost a (c/2)*2) ≤ B a := by
    linarith only [hb, mul_pos hA (hp a)]
  refine ⟨hfit,h₁.1,h₁.2.trans ?_,h₂.1,h₂.2.trans ?_,h₃.1,h₃.2.trans ?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb hM
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hb'' hΔ.le
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb' (exp_pos _).le

end GsqgSingular.LateGraph
