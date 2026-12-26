/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphHigh

@[expose] public section

/-!
# The free input and observations of the differentiated kernel

At the free input every jet of order at most j is paid for by the
single jth width. At the output this same width is divided out.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet GraphKernel
open Horizontal.Capped (Grid)

variable (p : Scale) {G : Grid} {ε : ℝ} {M : ℕ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : Jet (domain ε) M →L[ℝ] H) {q : ℝ → ℂ}
    (hτ : ∀ x, tau q (value 0 x) = Real.sqrt 2 * ‖ι x‖)

def free (z : p.Layer G ε M) (i : ℤ) := p.r * p.energy ι (G.freq i) (p.mode z i)

theorem free_nonneg (z : p.Layer G ε M) (i : ℤ) : 0 ≤ p.free ι z i :=
  mul_nonneg p.amplitude.le (p.energy_nonneg _ _ _)

theorem free_le (z : p.Layer G ε M) (i : ℤ) :
    p.free ι z i ≤ (p.r * p.L^5) * p.item ι z i := by
  rw [free,mul_assoc]
  exact mul_le_mul_of_nonneg_left (p.energy_le_total _ _ _) p.amplitude.le

theorem free_discount (z : p.Layer G ε M) (i : ℤ) :
    Propagator.energyDiscount p.L (G.freq i) * p.free ι z i ≤ p.r * p.item ι z i := by
  rw [free,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (p.discounted_le _ _ _) p.amplitude.le

include hτ in
theorem energy_input (z : p.Layer G ε M) (i : ℤ) (t : p.J) :
    p.W.factor (G.freq i) t * (P 1 (G.freq i)^M * tau q (value 0 (p.raw z i t))) ≤
      p.free ι z i := by
  obtain ⟨s,rfl⟩ := p.clock.surjective t
  rw [p.factor_eq,P,one_mul,hτ,← mul_assoc (_ ^ _),← mul_assoc]
  exact p.energy_lower ι _ (p.mode z i) s

include hτ in
theorem energy_output (u : p.Layer G ε M) (i : ℤ) {B : ℝ}
    (h : ∀ t, p.W.factor (G.freq i) t * P 1 (G.freq i)^M *
      tau q (value 0 (p.raw u i t)) ≤ B) :
    p.free ι u i ≤ B := by
  rw [free,← le_div_iff₀' p.amplitude,p.energy_eq]
  apply p.part_le
  intro s
  apply div_le_div_of_nonneg_right _ p.amplitude.le
  have ht := h (p.clock s)
  rw [p.factor_eq,P,one_mul,hτ,← mul_assoc,mul_assoc (Real.exp _)] at ht
  exact ht

theorem jet_output (u : p.Layer G ε M) (i : ℤ) (r : Fin (M+1)) {B : ℝ}
    (h : ∀ t, p.W.factor (G.freq i) t * P 1 (G.freq i)^(M-r.val) *
      ‖coord (domain ε) M r (p.raw u i t)‖ ≤ B) :
    p.width r.val * p.jet (G.freq i) (p.mode u i) r.val ≤ B := by
  rw [← le_div_iff₀' (p.width_pos _),p.jet_eq]
  apply p.part_le
  intro s
  apply div_le_div_of_nonneg_right _ (p.width_pos _).le
  rw [component_val]
  have ht := h (p.clock s)
  rw [p.factor_eq,P,one_mul] at ht
  exact ht

theorem partial_input (z : p.Layer G ε M) (i : ℤ) (t : p.J) (r : Fin (M+1)) :
    p.W.factor (G.freq i) t * partialCost (G.freq i) (p.raw z i t) r.val ≤
      p.width r.val * p.item ι z i := by
  obtain ⟨s,rfl⟩ := p.clock.surjective t
  rw [p.factor_eq,partialCost,P,one_mul,Finset.mul_sum]
  have he : r.val+1 ≤ M+1 := r.isLt
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono he) (fun j _ _ => p.jet_nonneg (G.freq i) (p.mode z i) j)).trans
    (p.jets_le ι _ _)) (p.width_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← mul_assoc]
  exact (p.jet_lower (G.freq i) (p.mode z i) s j).trans
    (mul_le_mul_of_nonneg_right
      (p.width_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (p.jet_nonneg _ _ _))

end GsqgSingular.FirstGraph.Scale
