/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeProduct
public import GsqgSingular.Horizontal.Series

@[expose] public section

/-!
# Total order in full lattice products

Every vertical order r contributes at most the r-th power of the number
of factors. This keeps a single analytic radius for all jet orders.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {E : Set ℝ} [CompactSpace E] {m : ℕ}

/-- The product estimate at one vertical order and arbitrary compatible
horizontal order. Only the arity of the second factor enters. -/
theorem component_step {ω a k l R : ℝ} (hω : 0 ≤ ω) (u v : Jet E m)
    (hv : ∀ r s : ℕ, r+s ≤ m → P ω l ^ s * ‖component E m r v‖ ≤ a^r * R)
    (r s : ℕ) (hrs : r+s ≤ m) :
    P ω (k+l) ^ s * ‖component E m r (prodCLM E m u v)‖ ≤
      (1+a)^r * (A ω k u * R) := by
  rw [component_eq E m (by omega : r ≤ m)]
  change P ω (k+l) ^ s * ‖leibniz E m r u v‖ ≤ _
  rw [add_pow, Finset.sum_mul, leibniz]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (P_nonneg hω _) _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [norm_smul, Complex.norm_natCast, mul_left_comm]
  have h := (mul_le_mul (pow_le_pow_left₀ (P_nonneg hω _) (P_le_mul hω k l) s)
    (norm_mul_le (component E m j u) (component E m (r-j) v)) (norm_nonneg _)
    (pow_nonneg (mul_nonneg (P_nonneg hω _) (P_nonneg hω _)) _))
  rw [mul_pow,mul_mul_mul_comm] at h
  have he := h.trans (mul_le_mul (component_le_A hω k u (by omega : j+s ≤ m))
    (hv (r-j) s (by omega))
    (mul_nonneg (pow_nonneg (P_nonneg hω _) _) (norm_nonneg _)) (A_nonneg hω _ _))
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (r.choose j))).trans_eq ?_
  ring

omit [CompactSpace T] in
theorem many_order {ω : ℝ} (hω : 0 ≤ ω) (t : T)
    (n : ℕ) (v : Fin (n+1) → C(T, Jet E m)) (k : Fin (n+1) → ℝ)
    (r s : ℕ) (hrs : r+s ≤ m) :
    P ω (∑ i, k i) ^ s * ‖component E m r (many n v t)‖ ≤
      (n+1 : ℝ)^r * ∏ i, A ω (k i) (v i t) := by
  induction n generalizing r s with
  | zero =>
    simpa [many] using component_le_A hω (k 0) (v 0 t) hrs
  | succ n ih =>
    rw [many, Fin.sum_univ_succ, Fin.prod_univ_succ,
      show ((n+1:ℕ):ℝ)+1 = 1+(n+1:ℝ) by push_cast; ring]
    exact component_step hω _ _ (ih (fun i => v i.succ) (fun i => k i.succ)) r s hrs

omit [CompactSpace T] in
theorem many_total {ω : ℝ} (hω : 0 ≤ ω) (t : T)
    (n : ℕ) (v : Fin (n+1) → C(T, Jet E m)) (k : Fin (n+1) → ℝ) :
    A ω (∑ i, k i) (many n v t) ≤
      (m+1 : ℝ) * (n+1 : ℝ)^m * ∏ i, A ω (k i) (v i t) := by
  have hp : 0 ≤ ∏ i, A ω (k i) (v i t) :=
    Finset.prod_nonneg fun _ _ => A_nonneg hω _ _
  rw [A, mul_assoc]
  refine (Finset.sum_le_card_nsmul _ _ ((n+1 : ℝ)^m * ∏ i, A ω (k i) (v i t))
    (fun i _ => ?_)).trans_eq ?_
  · have h := many_order hω t n v k i.val (m-i.val) (by omega)
    rw [component_val] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by simp) (show i.val ≤ m by omega)) hp)
  · simp

variable {G : Grid} {W : Weights T} {K : ℝ≥0∞}

/-- All inputs are in the same path space. -/
def product (G : Grid) (W : Weights T) (m n : ℕ)
    (hl : LocalPieces E) (hd : UniqueDiffOn ℝ E) (hw : ∀ t, W.w t ≤ 1) :
    Capped.Family G (fun _ : Fin (n+1) => W) W E m where
  symbol _ := manyLinear m n hl hd
  cost := (m+1 : ℝ) * (n+1 : ℝ)^m
  nonneg := by positivity
  radius _ _ := le_rfl
  time t := by
    rw [Fin.prod_const, pow_succ]
    exact mul_le_of_le_one_left (W.w_pos t).le (pow_le_one₀ (W.w_pos t).le (hw t))
  bound k v t := many_total (W.ω_pos t).le t n v (fun i => G.freq (k i))

def multiply (n : ℕ) (hl : LocalPieces E) (hd : UniqueDiffOn ℝ E) (hw : ∀ t, W.w t ≤ 1) :
    Space G K W E m →L[ℂ]
      ContinuousMultilinearMap ℂ (fun _ : Fin n => Space G K W E m) (Space G K W E m) :=
  ((product G W m n hl hd hw).operator K).curryLeft

theorem multiply_norm (n : ℕ) (hl : LocalPieces E) (hd : UniqueDiffOn ℝ E)
    (hw : ∀ t, W.w t ≤ 1) (b : Space G K W E m) :
    ‖multiply n hl hd hw b‖ ≤ (m+1 : ℝ) * (n+1 : ℝ)^m * ‖b‖ := by
  refine ((multiply n hl hd hw).le_opNorm b).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [multiply, ContinuousMultilinearMap.curryLeft_norm]
  exact Capped.Family.operator_norm _ _

def eval (G : Grid) (K : ℝ≥0∞) (W : Weights T) (m : ℕ) (x : ℝ) (t : T) (y : E) :
    Space G K W E m →L[ℂ] ℂ :=
  (coordCLM E m 0 y).comp (synth G K W E m x t)

theorem eval_le (x : ℝ) (t : T) (y : E) (u : Space G K W E m) :
    ‖eval G K W m x t y u‖ ≤ W.w t * ‖u‖ :=
  (norm_coordCLM_le E m 0 y _).trans (wave_sum_bound _ _ _)

theorem eval_multiply (n : ℕ) (hl : LocalPieces E) (hd : UniqueDiffOn ℝ E)
    (hw : ∀ t, W.w t ≤ 1) (b u : Space G K W E m) (x : ℝ) (t : T) (y : E) :
    eval G K W m x t y (multiply n hl hd hw b (fun _ => u)) =
      eval G K W m x t y b * eval G K W m x t y u ^ n := by
  let U : Fin (n+1) → Weights T := fun _ => W
  have ht : ∀ t, (∏ i, (U i).w t) ≤ W.w t := (product G W m n hl hd hw).time
  let v : Fin (n+1) → Space G K W E m := Fin.cons b (fun _ => u)
  have h := product_identity (G := G) (U := U) hl hd (fun _ _ => le_rfl)
    (fun _ _ => le_rfl) ht v x t y
  rw [Fin.prod_univ_succ] at h
  simp only [U, v, Fin.cons_zero, Fin.cons_succ] at h
  rw [← Fin.prod_const]
  exact h

end GsqgSingular.YoungStrip
