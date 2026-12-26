/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedAway
public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section

/-!
# A quantitative exceptional set

For all truncations, and then on the whole limiting history,
the velocity is Lipschitz away from an exponentially small ball.
We use the same older and younger split as in the local argument.
Here the older cost grows with the index of the last retained layer.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Real
namespace GsqgSingular.Causal.Observed.EndMap

open Scales LayerScale SmoothStability SmoothLimit StripLimit

local instance : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩

variable {α b first c C r A D t : ℝ} {g : Rows} {q : Profile}
  {u : ℕ → Velocity} {θ : ℕ → Path} {f : ℕ → Smooth}
  {p : Smooth} {χ : Path} {v : Velocity} {φ : ℕ → ℕ} {i j n : ℕ}

def tube (b : ℝ) (i : ℕ) := Real.exp (-(1/2:ℝ) * L b i ^ (9/10:ℝ))

theorem tube_pos (b : ℝ) (i : ℕ) : 0 < tube b i := Real.exp_pos _

theorem tube_eq (b : ℝ) (i : ℕ) : tube b i = w b i ^ ((1:ℝ)/2) := by
  rw [Real.rpow_def_of_pos (w_pos b i),log_w,tube]
  congr 1
  ring

theorem tube_anti (hb : 0 < b) : Antitone (tube b) := by
  intro i j h
  rw [tube_eq,tube_eq]
  exact Real.rpow_le_rpow (w_pos _ _).le ((w_strictAnti hb).antitone h) (by norm_num)

theorem tube_small (hb : 0 < b) :
    ∀ᶠ i in atTop, 4 * (Q b (i+1) * w b i) ≤ tube b i := by
  have hp : (0:ℝ) < 9/10 := by norm_num
  have h := (Subexponential.const hb hp (show (0:ℝ) < 4 by norm_num)).mul
    (Subexponential.scale_Q hb hp 1)
  filter_upwards [h.absorb (show (1:ℝ)/2 < 1 by norm_num)] with i hi
  simpa only [tube,w,neg_one_mul,mul_assoc] using hi

theorem project_shorter (x y : Point) :
    dist (Quotient.project x) (Quotient.project y) ≤ dist x y := by
  rw [dist_eq_norm,← map_sub,dist_eq_norm,Prod.norm_def,Prod.norm_def]
  exact max_le_max QuotientAddGroup.norm_mk_le_norm QuotientAddGroup.norm_mk_le_norm

theorem sparse_tube (h : Sparse b q) (hb : 0 < b)
    (he : ∀ n i, i ≤ n → ∀ t ∈ Icc 0 (T b), Periodic (q n i t)) :
    ∀ᶠ i in atTop, ∀ n j, i+2 ≤ j → j ≤ n → ∀ t ∈ Icc 0 (T b),
      ∀ x : Point, 4 * tube b i ≤ ‖Quotient.project x‖ →
        ∀ y ∈ closedBall x (2 * tube b i), q n j t y = 0 := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (tube_small hb)
  filter_upwards [eventually_ge_atTop k] with i hi
  intro n j hj hj' t ht x hx y hy
  obtain ⟨l,rfl⟩ : ∃ l : ℕ, j = l+2 := ⟨j-2,by omega⟩
  obtain ⟨w,hw,m,rfl⟩ := Quotient.exists_cell y
  by_contra hn
  have hh : Quotient.project (w + lattice m) = Quotient.project w := by
    rw [map_add,Quotient.project_lattice,add_zero]
  have ht' : ‖Quotient.project w‖ ≤ ‖w‖ := by
    simpa only [map_zero,dist_zero_right] using project_shorter w 0
  have hr := ((project_shorter (w+lattice m) x).trans (mem_closedBall.mp hy))
  rw [hh,dist_comm,dist_eq_norm] at hr
  have hw' : q n (l+2) t w ≠ 0 := by
    rwa [he _ _ hj' t ht w m] at hn
  have hm := (h.2.2 _ _ hj' t ht w hw hw').trans
    ((hk l (by omega)).trans (tube_anti hb (by omega : i ≤ l)))
  linarith only [hx,ht',hm,hr,norm_sub_norm_le (Quotient.project x) (Quotient.project w),
    tube_pos b i]

theorem tube_sq (b : ℝ) (i : ℕ) : tube b i ^ 2 = w b i := by
  rw [tube_eq,← Real.rpow_mul_natCast (w_pos b i).le]
  norm_num

def tailCost (α b : ℝ) (j : ℕ) := H b j * w b (j-1) ^ (α/2)

theorem tailCost_pos (α b : ℝ) (j : ℕ) : 0 < tailCost α b j :=
  mul_pos (H_pos _ _) (Real.rpow_pos_of_pos (w_pos _ _) _)

theorem tail_summable (ha : 0 < α) (hb : 0 < b) :
    Summable (tailCost α b) := by
  rw [← summable_nat_add_iff 1]
  simpa only [tailCost,Nat.add_sub_cancel,Real.rpow_zero,one_mul] using
    summable_holder hb (half_pos ha) 0

theorem tail_small (ha : 0 < α) (hb : 0 < b) (hc : 0 < c)
    (hg : Growth b c C n (g n)) (hi : i+1 ≤ j) (hj : j ≤ n) :
    |amplitudes α b first g n j| / tube b i ^ α ≤ tailCost α b j := by
  obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
  have hm : 1 ≤ g n k (T b) :=
    (Real.one_le_exp_iff.mpr (mul_nonneg hc.le (L_pos _ _).le)).trans
      (hg.terminal k (by omega)).1
  have hw := w_pos b k
  have ht := tube_pos b i
  have ht' := tube_pos b k
  have hz : 0 < g n k (T b) := zero_lt_one.trans_le hm
  have h : (w b k / g n k (T b)) / tube b i ≤ tube b k := by
    apply (div_le_iff₀ ht).mpr
    exact (div_le_self hw.le hm).trans
      ((tube_sq _ _).symm.le.trans ((sq _).le.trans
        (mul_le_mul_of_nonneg_left (tube_anti hb (by omega : i ≤ k)) ht'.le)))
  rw [amplitudes,amplitude_succ,abs_of_pos (mul_pos (H_pos _ _)
    (Real.rpow_pos_of_pos (div_pos hw hz) _)),mul_div_assoc,
    ← Real.div_rpow (div_pos hw hz).le ht.le,tailCost,Nat.add_sub_cancel]
  refine mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow (div_pos (div_pos hw hz) ht).le h ha.le).trans_eq ?_) (H_pos _ _).le
  rw [tube_eq,← Real.rpow_mul hw.le]
  congr 1
  ring

def oldCost (α b D : ℝ) (j : ℕ) := 2 * pvConstant α * (4 * H b j) * (D * Q b j ^ D)

theorem oldCost_pos (ha : 1 < α) (hD : 0 < D) (b : ℝ) (j : ℕ) :
    0 < oldCost α b D j :=
  mul_pos (mul_pos (mul_pos zero_lt_two (pvConstant_pos ha))
    (mul_pos (by norm_num) (H_pos _ _))) (mul_pos hD (Real.rpow_pos_of_pos (Q_pos _ _) _))

theorem old_sum (ha : 1 < α) (hb : 1 ≤ b) (hD : 0 < D) (i : ℕ) :
    ∑ j ∈ Finset.range (i+1), oldCost α b D j ≤ 16 * pvConstant α * D * Q b i ^ (D+3) := by
  have hp := pvConstant_pos ha
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), (8 * pvConstant α * D * Q b i ^ D) * H b j := by
      apply Finset.sum_le_sum
      intro j hj
      have hQ := Real.rpow_le_rpow (Q_pos _ _).le
        ((Q_strictMono (zero_lt_one.trans_le hb)).monotone
          (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) hD.le
      have hH := H_pos b j
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ hD.le)
        (show 0 ≤ 2 * pvConstant α * (4 * H b j) by positivity)).trans_eq (by ring)
    _ ≤ (8 * pvConstant α * D * Q b i ^ D) * (2 * Q b i ^ 3) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((H_sum_le hb i).trans
        (mul_le_mul_of_nonneg_left (H_le_Q_cube b i) zero_le_two)) (by
          have := Q_pos b i
          positivity)
    _ = _ := by
      rw [Real.rpow_add (Q_pos _ _),Real.rpow_ofNat]; ring

end GsqgSingular.Causal.Observed.EndMap
