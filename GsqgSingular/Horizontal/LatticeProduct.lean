/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeSynthesis
public import GsqgSingular.Horizontal.Product

@[expose] public section

/-!
# Every product is the full convolution

For any positive number of factors the product of the synthesized
graphs is exactly the synthesis of the complete convolution. Each
factor can carry its own weight. The constant does not depend on the
cap, the lattice or any later choice of output projection.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Set Function
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T}
    {E : Set ℝ} [CompactSpace E] {m n : ℕ}

/-- The pointwise jet product, without any frequency projection. -/
def many : (n : ℕ) → (Fin (n+1) → C(T, Jet E m)) → C(T, Jet E m)
  | 0, v => v 0
  | n+1, v => pathProd (v 0) (many n fun i => v i.succ)

omit [CompactSpace T] in
theorem many_value (n : ℕ) (v : Fin (n+1) → C(T, Jet E m)) (t : T) (y : E) :
    coordCLM E m 0 y (many n v t) = ∏ i, coordCLM E m 0 y (v i t) := by
  induction n with
  | zero => simp [many]
  | succ n ih =>
    rw [many, Fin.prod_univ_succ]
    exact (coordCLM_zero_prod E m y _ _).trans (congrArg (_ * ·) (ih _))

omit [CompactSpace T] in
theorem many_update [DecidableEq (Fin (n+1))] (v : Fin (n+1) → C(T, Jet E m))
    (i : Fin (n+1)) (a : C(T, Jet E m)) (t : T) (y : E) :
    coordCLM E m 0 y (many n (update v i a) t) =
      coordCLM E m 0 y (a t) * ∏ l ∈ Finset.univ.erase i, coordCLM E m 0 y (v l t) := by
  rw [many_value, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun l hl => ?_)
  rw [update_of_ne (Finset.mem_erase.mp hl).1]

def manyLinear (m n : ℕ) (hl : LocalPieces E) (hd : UniqueDiffOn ℝ E) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin (n+1) => C(T, Jet E m)) C(T, Jet E m) where
  toFun := many n
  map_update_add' := by
    intro _ v i a b
    refine ContinuousMap.ext fun t => coord_zero_injective E m hl hd (ContinuousMap.ext fun y => ?_)
    rw [← coordCLM_apply, ← coordCLM_apply]
    simp only [add_apply, map_add, many_update, add_mul]
  map_update_smul' := by
    intro _ v i c a
    refine ContinuousMap.ext fun t => coord_zero_injective E m hl hd (ContinuousMap.ext fun y => ?_)
    rw [← coordCLM_apply, ← coordCLM_apply]
    simp only [smul_apply, map_smul, many_update, RingHom.id_apply, smul_eq_mul, mul_assoc]

omit [CompactSpace T] in
theorem many_bound (n : ℕ) (v : Fin (n+1) → C(T, Jet E m)) (t : T) {ω : ℝ} (hω : 0 ≤ ω)
    (k : Fin (n+1) → ℝ) :
    A ω (∑ i, k i) (many n v t) ≤ ((2:ℝ)^(m+1)-1)^n * ∏ i, A ω (k i) (v i t) := by
  have hc : 0 ≤ (2 : ℝ)^(m+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  induction n with
  | zero => simp [many]
  | succ n ih =>
    rw [many, Fin.sum_univ_succ, Fin.prod_univ_succ]
    refine (A_prod hω _ _ _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (ih (fun i => v i.succ) (fun i => k i.succ))
      (mul_nonneg hc (A_nonneg hω _ _))).trans_eq ?_
    rw [pow_succ]
    ring

variable {U : Fin (n+1) → Weights T}

def product (G : Grid) (m : ℕ) (hl : LocalPieces E) (hd : UniqueDiffOn ℝ E)
    (hω : ∀ t i, W.ω t ≤ (U i).ω t) (hρ : ∀ t i, W.ρ t ≤ (U i).ρ t)
    (hw : ∀ t, (∏ i, (U i).w t) ≤ W.w t) : Family G U W E m where
  symbol _ := manyLinear m n hl hd
  cost := ((2:ℝ)^(m+1)-1)^n
  nonneg := pow_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) _
  radius := hρ
  time := hw
  bound k v t := by
    refine (many_bound n v t (W.ω_pos t).le (fun i => G.freq (k i))).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun i _ => A_nonneg (W.ω_pos t).le _ _)
      (fun i _ => A_mono (W.ω_pos t).le (hω t i) _ _))
      (pow_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) _)

theorem product_identity (hl : LocalPieces E) (hd : UniqueDiffOn ℝ E)
    (hω : ∀ t i, W.ω t ≤ (U i).ω t) (hρ : ∀ t i, W.ρ t ≤ (U i).ρ t)
    (hw : ∀ t, (∏ i, (U i).w t) ≤ W.w t)
    (u : ∀ i, Space G K (U i) E m) (x : ℝ) (t : T) (y : E) :
    coordCLM E m 0 y (synth G K W E m x t ((product G m hl hd hω hρ hw).operator K u)) =
      ∏ i, coordCLM E m 0 y (synth G K (U i) E m x t (u i)) := by
  let c := coordCLM E m 0 y
  let f := fun i j => c (wave (u i) x t j)
  have h (i : Fin (n+1)) : Summable (fun j => ‖f i j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => norm_coordCLM_le E m 0 y _) (wave_absolute (u i) x t)
  have he (k : Fin (n+1) → ℤ) :
      c (phase G (∑ i, k i) x • (product G m hl hd hω hρ hw).symbol k (paths u k) t) =
      ∏ i, f i (k i) := by
    change c (phase G (∑ i, k i) x • many n (paths u k) t) = _
    simp only [f, c, wave, map_smul, smul_eq_mul, many_value, phase_sum, Finset.prod_mul_distrib]
    rfl
  have ha := c.hasSum ((product G m hl hd hω hρ hw).synthesis u x t)
  simp only [he] at ha
  exact ha.tsum_eq.symm.trans ((tuple_sum h).2.trans
    (Finset.prod_congr rfl fun i _ => (c.hasSum (synth_hasSum (u i) x t)).tsum_eq))

end GsqgSingular.Horizontal.Capped
