/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetMask

@[expose] public section

/-!
# Pointwise reconstruction of the cutoff powers

Every use of a two-sided series comes with absolute summability.
The product identity is obtained from the absolutely summable full
matrix indexed by the input and output Fourier frequencies.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal.Capped

variable {G : Grid} {K ρ B : ℝ} {a : ℕ} {C D : ℤ → ℂ}

theorem mask_series (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hc : Summable (windowCost G a K ρ C)) (x : ℝ) :
    Summable (fun n : ℤ => ‖GraphKernel.phase (G.freq n * x) * C n‖) ∧
    HasSum (fun n : ℤ => GraphKernel.phase (G.freq n * x) * C n) (expansion G C x) := by
  have h (n : ℤ) :
      ‖GraphKernel.phase (G.freq n * x) * C n‖ ≤ windowCost G a K ρ C n := by
    rw [norm_mul,GraphKernel.norm_phase,one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (gridWeight_one G a hK hρ n)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hc
  exact ⟨hs,hs.of_norm.hasSum⟩

theorem mask_phase (G : Grid) (n k : ℤ) (x : ℝ) :
    GraphKernel.phase (G.freq n * x) =
      GraphKernel.phase (G.freq k * x) * GraphKernel.phase (G.freq (n-k) * x) := by
  have he : G.freq n * x = G.freq k * x + G.freq (n-k) * x := by
    rw [← add_mul,← G.freq_add,add_comm,sub_add_cancel]
  rw [he]
  simp only [GraphKernel.phase,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem mask_product_synth (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hc : Summable (windowCost G a K ρ C)) (hd : Summable (windowCost G a K ρ D)) (x : ℝ) :
    expansion G (maskProduct C D) x = expansion G C x * expansion G D x := by
  let c := fun n => GraphKernel.phase (G.freq n * x) * C n
  let d := fun n => GraphKernel.phase (G.freq n * x) * D n
  let f := fun k n => GraphKernel.phase (G.freq n * x) * (C k * D (n-k))
  have h : Summable (Function.uncurry f) := by
    refine Summable.of_norm_bounded (maskMatrix_row hc hd).1 ?_
    intro w
    simp only [Function.uncurry,f,norm_mul,GraphKernel.norm_phase,one_mul]
    simpa only [norm_mul] using maskMatrix_abs G a hK hρ C D w.1 w.2
  have he (k : ℤ) : ∑' n, f k n = c k * ∑' n, d n := by
    have hs : ∑' n : ℤ, d (n-k) = ∑' n, d n := by
      simpa only [Equiv.coe_addRight,sub_eq_add_neg] using (Equiv.addRight (-k)).tsum_eq d
    rw [← hs,← tsum_mul_left]
    refine tsum_congr fun n => ?_
    unfold f c d
    rw [mask_phase G n k x]
    ring
  calc
    _ = ∑' n, ∑' k, f k n := tsum_congr fun n => by
      simp only [maskProduct,f,tsum_mul_left]
    _ = ∑' k, ∑' n, f k n := h.tsum_comm
    _ = ∑' k, c k * ∑' n, d n := tsum_congr he
    _ = _ := by simp only [c,d,tsum_mul_right,expansion]

theorem maskPower_synth (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hc : Summable (windowCost G a K ρ C)) (j : ℕ) (x : ℝ) :
    expansion G (maskPower C j) x = expansion G C x ^ j := by
  induction j with
  | zero =>
    rw [pow_zero,expansion,tsum_eq_single (0:ℤ)]
    · simp [maskPower,GraphKernel.phase]
    · intro n hn
      simp [maskPower,hn]
  | succ j ih =>
    rw [maskPower,mask_product_synth hK hρ (maskPower_cost hK hρ hc le_rfl j).1 hc,
      ih,pow_succ]

theorem maskPower_series (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hc : Summable (windowCost G a K ρ C)) {η : ℝ → ℂ}
    (hη : ∀ x, expansion G C x = η x) (j : ℕ) (x : ℝ) :
    HasSum (fun n : ℤ => GraphKernel.phase (G.freq n*x) * maskPower C j n) (η x ^ j) := by
  rw [← hη x,← maskPower_synth hK hρ hc]
  exact (mask_series hK hρ (maskPower_cost hK hρ hc le_rfl j).1 x).2

end GsqgSingular.PacketBudget
