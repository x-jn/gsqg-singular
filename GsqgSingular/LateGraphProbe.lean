/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphMask

@[expose] public section

/-!
# A time supremum for the moving graph norms

The nonnegative relative allowance d may jump at the joining time.
All suprema are of bounded sets. The weight w in the denominator
comes from the continuous envelope used for the graph space.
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
  {K ρ k : ℝ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

structure Probe (W : Weights T) (E : Set ℝ) [CompactSpace E] (m : ℕ)
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] where
  map : Jet E m →L[ℂ] H
  order : ℕ
  order_le : order ≤ m
  d : T → ℝ
  d_nonneg : ∀ t, 0 ≤ d t
  cost : ℝ
  nonneg : 0 ≤ cost
  upper : ∀ k t u, d t * (1+|k|)^order * ‖map u‖ ≤ cost * A (W.ω t) k u

namespace Probe
variable (p : Probe W E m H)

def scale (K k : ℝ) (t : T) :=
  (atFreq W (ENNReal.ofReal K) k).factor k t * (p.d t * (1+|k|)^p.order)

def point (K k : ℝ) (v : C(T,Jet E m)) (t : T) := p.scale K k t * ‖p.map (v t)‖

def value (K k : ℝ) (v : C(T,Jet E m)) := sSup (range (p.point K k v))

omit [CompactSpace T] [Nonempty T] in
theorem scale_nonneg (K k : ℝ) (t : T) : 0 ≤ p.scale K k t :=
  mul_nonneg ((atFreq W (ENNReal.ofReal K) k).factor_pos k t).le
    (mul_nonneg (p.d_nonneg t) (by positivity))

omit [Nonempty T] in
theorem point_bound (K k : ℝ) (v : C(T,Jet E m)) (t : T) :
    p.point K k v t ≤ p.cost * weight W (ENNReal.ofReal K) k v := by
  let V := atFreq W (ENNReal.ofReal K) k
  have hb := mul_le_mul_of_nonneg_left (p.upper k t (v t)) (V.factor_pos k t).le
  rw [point,scale,mul_assoc]
  apply hb.trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (V.le_envelope k v t) p.nonneg

omit [Nonempty T] in
theorem bounded (K k : ℝ) (v : C(T,Jet E m)) : BddAbove (range (p.point K k v)) := by
  refine ⟨p.cost * weight W (ENNReal.ofReal K) k v,?_⟩
  rintro _ ⟨t,rfl⟩
  exact p.point_bound K k v t

omit [Nonempty T] in
theorem point_le (K k : ℝ) (v : C(T,Jet E m)) (t : T) :
    p.point K k v t ≤ p.value K k v := le_csSup (p.bounded ..) (mem_range_self _)

omit [CompactSpace T] in
theorem value_le {v : C(T,Jet E m)} {B : ℝ} (h : ∀ t, p.point K k v t ≤ B) :
    p.value K k v ≤ B := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨t,rfl⟩
  exact h t

theorem value_nonneg (K k : ℝ) (v : C(T,Jet E m)) : 0 ≤ p.value K k v := by
  let t := Classical.arbitrary T
  exact (mul_nonneg (p.scale_nonneg K k t) (norm_nonneg _)).trans (p.point_le K k v t)

theorem value_bound (K k : ℝ) (v : C(T,Jet E m)) :
    p.value K k v ≤ p.cost * weight W (ENNReal.ofReal K) k v :=
  p.value_le (p.point_bound K k v)

theorem value_zero (K k : ℝ) : p.value K k 0 = 0 := by
  refine le_antisymm (p.value_le (fun t => ?_)) (p.value_nonneg ..)
  simp only [point,zero_apply,map_zero,norm_zero,mul_zero,le_refl]

theorem value_add (K k : ℝ) (u v : C(T,Jet E m)) :
    p.value K k (u+v) ≤ p.value K k u + p.value K k v := by
  refine p.value_le fun t => le_trans ?_ (add_le_add (p.point_le K k u t) (p.point_le K k v t))
  rw [point,point,point,add_apply,map_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le ..) (p.scale_nonneg ..)

theorem value_hasSum {v : ℤ → C(T,Jet E m)} {w : C(T,Jet E m)} {b : ℤ → ℝ} {B : ℝ}
    (hs : HasSum v w) (ht : HasSum b B) (h : ∀ j, p.value K k (v j) ≤ b j) :
    p.value K k w ≤ B := by
  refine p.value_le fun t => ?_
  have hm := (p.map.hasSum (hasSum_apply hs t)).const_smul ((p.scale K k t):ℂ)
  have he (x : Jet E m) : ‖(p.scale K k t:ℂ) • p.map x‖ = p.scale K k t * ‖p.map x‖ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p.scale_nonneg ..)]
  rw [point,← he]
  exact hm.norm_le_of_bounded ht (fun j => (he _).trans_le ((p.point_le K k (v j) t).trans (h j)))

omit [CompactSpace T] [Nonempty T] in
theorem scale_shift (h : Admissible W K ρ) (k ξ : ℝ) (t : T) :
    p.scale K (k+ξ) t ≤ multiplier m K ρ ξ * p.scale K k t := by
  have hw : (1+|k+ξ|)^p.order ≤ (1+|k|)^p.order * (1+|ξ|)^m := by
    have hs : 1 + |k+ξ| ≤ (1+|k|)*(1+|ξ|) := by simpa only [P,one_mul] using P_le_mul zero_le_one k ξ
    refine (pow_le_pow_left₀ (by positivity) hs _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) p.order_le) (by positivity)
  unfold scale
  refine (mul_le_mul (factor_shift h k ξ t) (mul_le_mul_of_nonneg_left hw (p.d_nonneg t))
    (mul_nonneg (p.d_nonneg t) (by positivity))
    (mul_nonneg (Real.exp_pos _).le ((atFreq W _ k).factor_pos k t).le)).trans_eq ?_
  unfold multiplier
  ring

theorem value_shift (h : Admissible W K ρ) (k ξ : ℝ) (z : ℂ) (v : C(T,Jet E m)) :
    p.value K (k+ξ) (z • v) ≤ multiplier m K ρ ξ * ‖z‖ * p.value K k v := by
  refine p.value_le fun t => ?_
  rw [point,smul_apply,map_smul,norm_smul]
  refine (mul_le_mul_of_nonneg_right (p.scale_shift h k ξ t) (by positivity)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (p.point_le K k v t)
    (show 0 ≤ multiplier m K ρ ξ * ‖z‖ by unfold multiplier; positivity))
  rw [point]
  exact le_of_eq (by ring)

theorem value_summable (u : Space G (ENNReal.ofReal K) W E m) :
    Summable (fun j => p.value K (G.freq j) (coeff u j)) :=
  Summable.of_nonneg_of_le (fun _ => p.value_nonneg ..) (fun _ => p.value_bound ..)
    ((hasSum_weight u).summable.mul_left p.cost)

end Probe
end GsqgSingular.LateGraph
