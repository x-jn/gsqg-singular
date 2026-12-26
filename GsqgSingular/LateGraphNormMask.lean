/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphNorm

@[expose] public section

/-!
# Localization in the moving norm

Only the first moment sees the L⁴⁵ price of the ramp. Taking the product
derivative also introduces the term with the undifferentiated primitive,
bounded using its ordinary graph norm.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 580000
open Set
open scoped ENNReal
namespace GsqgSingular.LateGraph
open Horizontal Horizontal.VerticalJet Horizontal.Capped PacketBudget

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
  {G : Grid} {W : Weights T} {E : Set ℝ} [CompactSpace E] {m : ℕ}
  {K ρ Δ B c : ℝ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {C : ℤ → ℂ} {i : ℕ}

/-- The counting measure on the signed lattice is invariant under
translation. This version preserves both iterated sums. -/
theorem conv_cost {a b : ℤ → ℝ} (ha : Summable a) (hb : Summable b)
    (ha₀ : ∀ n, 0 ≤ a n) (hb₀ : ∀ n, 0 ≤ b n) :
    (∀ j, Summable (fun n => a n * b (j-n))) ∧
    Summable (fun j => ∑' n, a n * b (j-n)) ∧
      ∑' j, ∑' n, a n * b (j-n) = (∑' n, a n) * ∑' j, b j := by
  have hs (n : ℤ) : HasSum (fun j => a n * b (j-n)) (a n * ∑' j, b j) :=
    (Equiv.addRight (-n)).hasSum_iff.mpr (hb.hasSum.mul_left (a n))
  have ht : Summable (fun n => ∑' j, a n * b (j-n)) :=
    (ha.mul_right (∑' j, b j)).congr fun n => (hs n).tsum_eq.symm
  have hu : Summable (Function.uncurry (fun n j => a n * b (j-n))) :=
    (summable_prod_of_nonneg (fun w => mul_nonneg (ha₀ w.1) (hb₀ (w.2-w.1)))).mpr
      ⟨fun n => (hs n).summable,ht⟩
  refine ⟨fun j => hu.prod_symm.prod_factor j, hu.prod_symm.prod,hu.tsum_comm.trans ?_⟩
  exact (tsum_congr fun n => (hs n).tsum_eq).trans (tsum_mul_right ..)

namespace GraphNorm
variable (Z : GraphNorm W E m H) (h : Admissible W K ρ)

theorem mask_bound (hs : Summable (windowCost G m K ρ C))
    (ht : Summable (shiftedCost G m K ρ Z.L C))
    (u : Space G (ENNReal.ofReal K) W E m) :
    Z.mass (h.mask G E m C u) ≤ (∑' n, shiftedCost G m K ρ Z.L C n) * Z.mass u := by
  have hL := zero_lt_one.trans_le Z.large
  have hn (n : ℤ) : 0 ≤ shiftedCost G m K ρ Z.L C n :=
    mul_nonneg (by positivity) (windowCost_nonneg ..)
  obtain ⟨hm,hw,he⟩ := conv_cost ht (Z.summable u) hn (fun j => Z.mode_nonneg ..)
  refine ((Z.summable _).tsum_le_tsum ?_ hw).trans_eq he
  intro j
  let V := fun n => C n • coeff u (j-n)
  have hb (n : ℤ) : Z.mode K (G.freq j) (V n) ≤
      shiftedCost G m K ρ Z.L C n * Z.mode K (G.freq (j-n)) (coeff u (j-n)) := by
    have hh := Z.mode_shift h (G.freq (j-n)) (G.freq n) (C n) (coeff u (j-n))
    rw [← G.freq_add,sub_add_cancel] at hh
    exact hh
  have hv := Summable.of_nonneg_of_le (fun n => Z.mode_nonneg K (G.freq j) (V n)) hb (hm j)
  exact (Z.mode_hasSum (h.mask_coeff hs u j) hv).trans (hv.tsum_le_tsum hb (hm j))

theorem localized (hb : CutBound G Δ i m K ρ B c)
    (u : Space G (ENNReal.ofReal K) W E m) :
    Z.mass (h.mask G E m (etaCoeff G Δ i) u) ≤
      (B * Real.log ((i:ℝ)+2) + Z.L^45 * (B/Δ)) * Z.mass u :=
  (Z.mask_bound h hb.summable (hb.shifted Z.large).1 u).trans
    (mul_le_mul_of_nonneg_right (hb.shifted Z.large).2 (Z.mass_nonneg u))

theorem localized_dx (hb : CutBound G Δ i m K ρ B c)
    (u : Space G (ENNReal.ofReal K) W E m) :
    Z.mass (h.mask G E m (dxCoeff G (etaCoeff G Δ i)) u) ≤
      Z.cost * ((B/Δ) * ‖u‖) := by
  have hp : 0 ≤ Z.cost := add_nonneg Z.energy.nonneg
    (Finset.sum_nonneg fun j _ => (Z.jet j).nonneg)
  refine (Z.mass_bound _).trans (mul_le_mul_of_nonneg_left ?_ hp)
  exact (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (h.mask_bounds hb E).2.1 (norm_nonneg u))

theorem localized_product (hb : CutBound G Δ i m K ρ B c)
    (u v : Space G (ENNReal.ofReal K) W E m) :
    Z.mass (h.mask G E m (etaCoeff G Δ i) v +
      h.mask G E m (dxCoeff G (etaCoeff G Δ i)) u) ≤
      (B * Real.log ((i:ℝ)+2) + Z.L^45 * (B/Δ)) * Z.mass v +
        Z.cost * ((B/Δ) * ‖u‖) :=
  (Z.mass_add _ _).trans (add_le_add (Z.localized h hb v) (Z.localized_dx h hb u))

theorem localized_selection {R F D A₀ N : ℝ} (hb : CutBound G Δ i m K ρ B c)
    (u v : Space G (ENNReal.ofReal K) W E m) (hi : (i:ℝ) ≤ N) (hB : 0 ≤ B)
    (hF : 0 ≤ F) (hu : ‖u‖ ≤ D * F) (hv : Z.mass v ≤ R * F)
    (hΔ : 0 < Δ) (hroom : Z.L^45 * R + Z.cost * D ≤ A₀ * Δ) :
    Z.mass (h.mask G E m (etaCoeff G Δ i) v +
      h.mask G E m (dxCoeff G (etaCoeff G Δ i)) u) ≤
        B * (R * Real.log (N+2) + A₀) * F := by
  have hp : 0 ≤ Z.cost := add_nonneg Z.energy.nonneg
    (Finset.sum_nonneg fun j _ => (Z.jet j).nonneg)
  have hL := zero_lt_one.trans_le Z.large
  have hlo : 1 ≤ (i:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hlog := Real.log_nonneg hlo
  have hlog' := Real.log_le_log (zero_lt_one.trans_le hlo)
    (show (i:ℝ)+2 ≤ N+2 by linarith)
  apply (Z.localized_product h hb u v).trans
  calc
    _ ≤ (B * Real.log (N+2) + Z.L^45 * (B/Δ)) * (R * F) +
        Z.cost * ((B/Δ) * (D * F)) := by
      exact add_le_add (mul_le_mul (add_le_add
        (mul_le_mul_of_nonneg_left hlog' hB) le_rfl) hv (Z.mass_nonneg v)
        (by have := hlog.trans hlog'; positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity)) hp)
    _ = B * (R * Real.log (N+2) + (Z.L^45 * R + Z.cost * D)/Δ) * F := by ring
    _ ≤ _ := by
      have he := (div_le_iff₀ hΔ).mpr hroom
      gcongr

end GraphNorm
end GsqgSingular.LateGraph
