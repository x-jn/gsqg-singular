/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetGrid
public import GsqgSingular.PacketBudgetSpread
public import GsqgSingular.GraphKernelFourier

@[expose] public section

/-!
# All convolution powers of a Fourier window

The zeroth power is the unit mode. At every positive power the integer
convolution is absolutely convergent and its two-sided lattice cost
is at most the corresponding power of the cost of the window.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal.Capped

variable {G : Grid} {K ρ B : ℝ} {a : ℕ} {C D : ℤ → ℂ}

def maskProduct (C D : ℤ → ℂ) (n : ℤ) :=
  ∑' k : ℤ, C k * D (n-k)

def maskPower (C : ℤ → ℂ) : ℕ → ℤ → ℂ
  | 0 => fun n => if n = 0 then 1 else 0
  | j+1 => maskProduct (maskPower C j) C

def expansion (G : Grid) (C : ℤ → ℂ) (x : ℝ) :=
  ∑' n : ℤ, GraphKernel.phase (G.freq n * x) * C n

theorem gridWeight_one (G : Grid) (a : ℕ) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (n : ℤ) :
    1 ≤ gridWeight G a K ρ n :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
    (Real.one_le_exp (mul_nonneg hρ (le_min (abs_nonneg _) hK)))

def maskMatrix (G : Grid) (a : ℕ) (K ρ : ℝ) (C D : ℤ → ℂ) (k n : ℤ) :=
  windowCost G a K ρ D (n-k) * windowCost G a K ρ C k

theorem maskMatrix_nonneg (G : Grid) (a : ℕ) (K ρ : ℝ) (C D : ℤ → ℂ) (k n : ℤ) :
    0 ≤ maskMatrix G a K ρ C D k n :=
  mul_nonneg (windowCost_nonneg ..) (windowCost_nonneg ..)

theorem maskMatrix_row (hc : Summable (windowCost G a K ρ C))
    (hd : Summable (windowCost G a K ρ D)) :
    let W := maskMatrix G a K ρ C D
    Summable (Function.uncurry W) ∧
    ∑' n, ∑' k, W k n =
      (∑' k, windowCost G a K ρ C k) * ∑' n, windowCost G a K ρ D n := by
  intro W
  have he (k : ℤ) := shift_sum hd k (windowCost G a K ρ C k)
  have hs : Summable (fun k => ∑' n, W k n) :=
    (hc.mul_left (∑' n, windowCost G a K ρ D n)).congr fun k => (he k).2.symm
  have hw : Summable (Function.uncurry W) :=
    (summable_prod_of_nonneg (fun w => maskMatrix_nonneg G a K ρ C D w.1 w.2)).mpr
      ⟨fun k => (he k).1,hs⟩
  refine ⟨hw,hw.tsum_comm.trans ?_⟩
  refine (tsum_congr fun k => (he k).2).trans ?_
  rw [tsum_mul_left,mul_comm]

theorem maskMatrix_entry (G : Grid) (a : ℕ) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (C D : ℤ → ℂ) (k n : ℤ) :
    gridWeight G a K ρ n * ‖C k * D (n-k)‖ ≤ maskMatrix G a K ρ C D k n := by
  have hw := gridWeight_add G a hK hρ (n-k) k
  rw [sub_add_cancel] at hw
  refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans_eq ?_
  rw [norm_mul,maskMatrix,windowCost,windowCost]
  ring

theorem maskMatrix_abs (G : Grid) (a : ℕ) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (C D : ℤ → ℂ) (k n : ℤ) :
    ‖C k * D (n-k)‖ ≤ maskMatrix G a K ρ C D k n :=
  (le_mul_of_one_le_left (norm_nonneg _) (gridWeight_one G a hK hρ n)).trans
    (maskMatrix_entry G a hK hρ C D k n)

theorem maskProduct_cost (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hc : Summable (windowCost G a K ρ C)) (hd : Summable (windowCost G a K ρ D)) :
    (∀ n : ℤ, Summable fun k : ℤ => ‖C k * D (n-k)‖) ∧
    Summable (windowCost G a K ρ (maskProduct C D)) ∧
    ∑' n, windowCost G a K ρ (maskProduct C D) n ≤
      (∑' k, windowCost G a K ρ C k) * ∑' n, windowCost G a K ρ D n := by
  obtain ⟨hw,he⟩ := maskMatrix_row hc hd
  have h₀ (n : ℤ) : Summable fun k : ℤ => ‖C k * D (n-k)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => maskMatrix_abs G a hK hρ C D k n) (hw.prod_symm.prod_factor n)
  have h₁ (n : ℤ) : windowCost G a K ρ (maskProduct C D) n ≤
      ∑' k, maskMatrix G a K ρ C D k n := by
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (h₀ n))
      (gridWeight_pos G a K ρ n).le).trans ?_
    rw [← tsum_mul_left]
    exact ((h₀ n).mul_left _).tsum_le_tsum
      (fun k => maskMatrix_entry G a hK hρ C D k n) (hw.prod_symm.prod_factor n)
  have hs : Summable (windowCost G a K ρ (maskProduct C D)) :=
    Summable.of_nonneg_of_le (windowCost_nonneg _ _ _ _ _) h₁ hw.prod_symm.prod
  exact ⟨h₀,hs,(hs.tsum_le_tsum h₁ hw.prod_symm.prod).trans_eq he⟩

theorem maskPower_zero (G : Grid) (a : ℕ) (hK : 0 ≤ K) (ρ : ℝ) (C : ℤ → ℂ) :
    HasSum (windowCost G a K ρ (maskPower C 0)) 1 := by
  have he : windowCost G a K ρ (maskPower C 0) = fun n => if n = 0 then 1 else 0 := by
    ext1 n
    by_cases hn : n = 0
    · subst n
      simp [windowCost,maskPower,gridWeight,multiplier,min_eq_left hK]
    · simp [windowCost,maskPower,hn]
  rw [he]
  exact hasSum_ite_eq 0 1

theorem maskPower_cost (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hc : Summable (windowCost G a K ρ C))
    (hb : ∑' n, windowCost G a K ρ C n ≤ B) (j : ℕ) :
    Summable (windowCost G a K ρ (maskPower C j)) ∧
    ∑' n, windowCost G a K ρ (maskPower C j) n ≤ B^j := by
  have h : 0 ≤ ∑' n, windowCost G a K ρ C n := tsum_nonneg (windowCost_nonneg _ _ _ _ _)
  have hB := h.trans hb
  induction j with
  | zero =>
    have h₀ := maskPower_zero G a hK ρ C
    exact ⟨h₀.summable,h₀.tsum_eq.le.trans (pow_zero B).symm.le⟩
  | succ j ih =>
    obtain ⟨_,h₁,h₂⟩ := maskProduct_cost hK hρ ih.1 hc
    rw [maskPower,pow_succ]
    exact ⟨h₁,h₂.trans (mul_le_mul ih.2 hb h (pow_nonneg hB j))⟩

end GsqgSingular.PacketBudget
