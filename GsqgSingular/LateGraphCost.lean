/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphFourier
public import GsqgSingular.PacketBudgetGrid

@[expose] public section

/-!
# The three cutoff sums over the full signed lattice (pk:cut)

The estimate at zero uses the full plateau length. The constant and
the Gevrey decay rate are independent of the iteration index, period
and vertical label.
-/

noncomputable section
open Real Filter
namespace GsqgSingular.LateGraph
open Horizontal.Capped (Grid)
open PacketBudget

def derivativeCost (G : Grid) (a : ℕ) (K ρ : ℝ) (C : ℤ → ℂ) (j : ℤ) :=
  |G.freq j| * windowCost G a K ρ C j

def highCost (G : Grid) (a : ℕ) (K ρ : ℝ) (C : ℤ → ℂ) (j : ℤ) :=
  if 1/4 ≤ |G.freq j| then windowCost G a K ρ C j else 0

structure CutBound (G : Grid) (Δ : ℝ) (i a : ℕ) (K ρ B c : ℝ) : Prop where
  fits : Fits G Δ i
  summable : Summable (windowCost G a K ρ (etaCoeff G Δ i))
  total : ∑' j, windowCost G a K ρ (etaCoeff G Δ i) j ≤ B * log ((i:ℝ)+2)
  derivative : Summable (derivativeCost G a K ρ (etaCoeff G Δ i))
  first : ∑' j, derivativeCost G a K ρ (etaCoeff G Δ i) j ≤ B/Δ
  high : Summable (highCost G a K ρ (etaCoeff G Δ i))
  tail : ∑' j, highCost G a K ρ (etaCoeff G Δ i) j ≤ B * exp (-c * √Δ)

theorem signed_sum {f : ℕ → ℝ} {g : ℤ → ℝ} {A B : ℝ}
    (hf : Summable f) (hb : ∑' n, f n ≤ B) (ha : 0 ≤ A)
    (hg : ∀ j, 0 ≤ g j) (hm : ∀ j, g j ≤ A * f j.natAbs) :
    Summable g ∧ ∑' j, g j ≤ 2*A*B := by
  have hp : ∀ n : ℕ, g n ≤ A * f n := fun n => by simpa using hm n
  have hn : ∀ n : ℕ, g (-n) ≤ A * f n := fun n => by simpa using hm (-n)
  have ht := hf.mul_left A
  have hs := Summable.of_nonneg_of_le (fun n => hg (n:ℕ)) hp ht
  have hr := Summable.of_nonneg_of_le (fun n : ℕ => hg (-(n:ℤ))) hn ht
  have he := HasSum.of_nat_of_neg (f := g) hs.hasSum hr.hasSum
  refine ⟨he.summable, ?_⟩
  rw [he.tsum_eq]
  have h₁ := hs.tsum_le_tsum hp ht
  have h₂ := hr.tsum_le_tsum hn ht
  rw [tsum_mul_left] at h₁ h₂
  linarith only [h₁,h₂,hg 0,mul_le_mul_of_nonneg_left hb ha]

theorem freq_step (G : Grid) {Δ : ℝ} (hΔ : 0 < Δ) (j : ℤ) :
    (j.natAbs:ℝ) * (Δ/G.N) / Δ = |G.freq j| := by
  rw [freq_natAbs]
  have hn : 0 < (G.N:ℝ) := by exact_mod_cast G.positive
  field_simp

theorem cost_ray {G : Grid} {Δ K ρ A c : ℝ} {i a : ℕ} (hΔ : 0 < Δ)
    (hc : ∀ j : ℤ, ‖etaCoeff G Δ i j‖ ≤
      A * (Δ/G.N * plateau ((i:ℝ)+2) (j.natAbs*(Δ/G.N))) *
        exp (-c * √(j.natAbs*(Δ/G.N)))) (j : ℤ) :
    windowCost G a K ρ (etaCoeff G Δ i) j ≤
      A * cutoffRay a K ρ c Δ ((i:ℝ)+2) (Δ/G.N) j.natAbs := by
  refine (mul_le_mul_of_nonneg_left (hc j) (gridWeight_pos G a K ρ j).le).trans_eq ?_
  rw [cutoffRay, freq_step G hΔ, gridWeight, multiplier, multiplier, abs_abs]
  ring

def grid (H l : ℝ) : Grid :=
  ⟨cells H l, by exact_mod_cast cells_pos H l⟩

theorem pk_cut {α H C ρ : ℝ} (ha : 1 < α) (hu : α < 2)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hρ : 0 < ρ) :
    ∃ (B : ℕ → ℝ) (c : ℝ), (∀ a, 0 < B a) ∧ 0 < c ∧
      ∀ᶠ l : ℝ in atTop, ∀ (a i : ℕ), i ≤ rounds (mass C l) →
        CutBound (grid H l) (radius α 30 l) i a (cap C l) ρ (B a) c := by
  obtain ⟨A,c,hA,hc,h⟩ := etaCoeff_decay
  let B := fun a => 16 * A * (momentCost a (c/2) + momentCost a (c/4))
  have hp (a : ℕ) : 0 < momentCost a (c/2) := moment_pos _ (by positivity)
  have hq (a : ℕ) : 0 < momentCost a (c/4) := moment_pos _ (by positivity)
  refine ⟨B,c/8,fun a => by unfold B; have := hp a; have := hq a; positivity,by positivity,?_⟩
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
