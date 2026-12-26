/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripLattice
public import GsqgSingular.CarrierStripGrid
public import GsqgSingular.LateGraphCompare

@[expose] public section

/-!
# Quadratic carrier weights and the moving-source norm

For early times the square in the envelope contributes an extra re.
The early source therefore costs D times re/Γ, even if D is large.
No estimate loses an additional inverse power of the final amplitude.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open LateGraph Propagator
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

variable {ε : ℝ} {m : ℕ} {K k : ℝ} {G : Capped.Grid}
    {E : Set ℝ} [CompactSpace E]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

namespace Allowance
variable (P : LateGraph.Moving)

def square : Weights P.Time where
  ω := 1
  ρ := P.W.ρ
  w := P.W.w ^ 2
  ω_pos _ := zero_lt_one
  ρ_nonneg := P.W.ρ_nonneg
  w_pos t := sq_pos_of_pos (P.allowance_pos t)

theorem square_eq (t : P.Time) : (square P).w t = P.allowance t ^ 2 := rfl

theorem r_upper (t : P.Time) : P.r t ≤ P.r₀ :=
  (P.r_mono t.property.2).trans_eq (by simp [LateGraph.Moving.r,amplitude])

theorem allowance_upper (t : P.Time) : P.allowance t ≤ P.r₀ :=
  (P.r_mono (max_le t.property.2 (neg_nonpos.mpr P.Spos.le))).trans_eq
    (by simp [LateGraph.Moving.r,amplitude])

def shrink (ε : ℝ) (m : ℕ) (h : P.r₀ ≤ 1) : Multiplier (square P) P.W (domain ε) m m :=
  inclusion (W := square P) (V := P.W) (domain ε) m
    (fun _ => le_rfl) (fun _ => le_rfl) (fun t => by
      change P.allowance t ^ 2 ≤ P.allowance t
      rw [sq]
      exact mul_le_of_le_one_right (P.allowance_pos _).le ((allowance_upper P t).trans h))

def path (G : Capped.Grid) (K ε : ℝ) (m : ℕ) (h : P.r₀ ≤ 1) :
    Strip (square P) G.measure ε m →L[ℂ] P.Paths G K (domain ε) m :=
  (toGrid G (ENNReal.ofReal K) P.W ε m).comp ((shrink P ε m h).map G.measure)

theorem path_coeff (h : P.r₀ ≤ 1) (u : Strip (square P) G.measure ε m) (i : ℤ) :
    Capped.coeff (path P G K ε m h u) i = coeff u (G.freq i) := by
  rw [path,ContinuousLinearMap.comp_apply,toGrid_coeff]
  exact (Capped.atoms_eq (G := G)).mp ((shrink P ε m h).map_coeff u) i

theorem point (K k : ℝ) (u : C(P.Time,Jet E m)) (t : P.Time) :
    Real.exp (P.radius t * Capped.height (ENNReal.ofReal K) k) * A 1 k (u t) ≤
      P.allowance t ^ 2 * (square P).envelope k u := by
  have ht := (square P).le_envelope k u t
  change Real.exp (P.radius t * |k|) / P.allowance t ^ 2 * A 1 k (u t) ≤ _ at ht
  rw [div_mul_eq_mul_div, div_le_iff₀' (sq_pos_of_pos (P.allowance_pos _))] at ht
  have hp : 0 ≤ P.radius t := P.W.ρ_nonneg t
  exact (mul_le_mul_of_nonneg_right (Real.exp_monotone
    (mul_le_mul_of_nonneg_left (Capped.height_le _ _) hp)) (A_nonneg zero_le_one _ _)).trans ht

theorem vertical (K k : ℝ) (u : C(P.Time,Jet E m)) (t : P.Time) (j : ℕ) :
    P.num K k (m-j) t * ‖component E m j (u t)‖ ≤
      P.allowance t ^ 2 * (square P).envelope k u := by
  rw [LateGraph.Moving.num,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (LateGraph.Moving.component_bound j k (u t))
    (Real.exp_pos _).le).trans (point P K k u t)

theorem work (K k : ℝ) (u : C(P.Time,Jet E m)) (t : P.Time) :
    P.work K k u t ≤ P.allowance t * (square P).envelope k u := by
  rw [LateGraph.Moving.work,div_mul_eq_mul_div,div_le_iff₀' (P.allowance_pos _),
    ← mul_assoc,← sq]
  exact point P K k u t


theorem energy (O : Observation E m H) (K k : ℝ) (u : C(P.Time,Jet E m)) :
    P.A0 O K k u ≤ Real.sqrt 2 * (square P).envelope k u := by
  have hn := (square P).envelope_nonneg k u
  refine (P.A0_le_iff O K k u (by positivity)).mpr ?_
  intro t ht
  have ha := vertical P K k u t 0
  rw [Nat.sub_zero,P.allowance_late ht.1] at ha
  refine (mul_le_mul_of_nonneg_left (O.bound _) (P.num_pos ..).le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _)).trans ?_
  have hb : P.r t ^ 2 ≤ P.r₀ * P.r t := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (r_upper P t) (P.r_pos _).le
  rw [mul_left_comm (P.r₀ * P.r t)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hn) (Real.sqrt_nonneg _)

theorem jet (K k : ℝ) (u : C(P.Time,Jet E m)) (j : ℕ) :
    P.Aj K k u j ≤ (square P).envelope k u := by
  have hn := (square P).envelope_nonneg k u
  refine (P.Aj_le_iff K k u j hn).mpr ?_
  intro t _
  refine (vertical P K k u t j).trans (mul_le_mul_of_nonneg_right ?_ hn)
  rw [sq]
  exact mul_le_mul (allowance_upper P t) (P.allowance_le_w j _) (P.allowance_pos _).le P.rpos.le

theorem early (K k : ℝ) (u : C(P.Time,Jet E m)) :
    P.sourceEarly K k u ≤ P.re / P.Γ * (square P).envelope k u := by
  rw [LateGraph.Moving.sourceEarly,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ P.Γpos.le
  apply P.slice_le (mul_nonneg P.re_pos.le ((square P).envelope_nonneg k u))
  intro t ht
  exact (work P K k u t).trans_eq (by rw [P.allowance_early ht.2])

def cost (m : ℕ) := Real.sqrt 2 + (1/P.L^37)*((m:ℝ)+1) + P.D*(P.re/P.Γ)

theorem cost_nonneg (m : ℕ) : 0 ≤ cost P m :=
  add_nonneg (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg
    (div_nonneg zero_le_one (pow_nonneg P.Lpos.le _)) (by positivity)))
    (mul_nonneg P.Dpos.le (div_nonneg P.re_pos.le P.Γpos.le))

theorem source_mode (O : Observation E m H) (K k : ℝ) (u : C(P.Time,Jet E m)) :
    P.Ymode O K k u ≤ cost P m * (square P).envelope k u := by
  have hj : (∑ j ∈ Finset.range (m+1), P.Aj K k u j) ≤
      ((m:ℝ)+1) * (square P).envelope k u := by
    refine (Finset.sum_le_sum (s := Finset.range (m+1))
      (g := fun _ => (square P).envelope k u) (fun j _ => jet P K k u j)).trans_eq ?_
    simp
  refine (add_le_add (add_le_add
    ((mul_le_of_le_one_left (P.A0_nonneg O K k u) (P.rate_le_one k)).trans (energy P O K k u))
    (mul_le_mul_of_nonneg_left hj (div_nonneg zero_le_one (pow_nonneg P.Lpos.le 37))))
    (mul_le_mul_of_nonneg_left (early P K k u) P.Dpos.le)).trans_eq ?_
  unfold cost
  ring

theorem source (O : Observation (domain ε) m H) (u : Strip (square P) G.measure ε m)
    (v : P.Paths G K (domain ε) m) (he : ∀ i, Capped.coeff v i = coeff u (G.freq i)) :
    P.Y O v ≤ cost P m * ‖u‖ := by
  refine hasSum_le ?_ (P.Y_summable O v).hasSum ((first_mass u).mul_left (cost P m))
  intro i
  rw [he i]
  exact source_mode P O K (G.freq i) _

theorem source_path (O : Observation (domain ε) m H) (h : P.r₀ ≤ 1)
    (u : Strip (square P) G.measure ε m) :
    P.Y O (path P G K ε m h u) ≤ cost P m * ‖u‖ :=
  source P O u _ (path_coeff P h u)

end Allowance
end GsqgSingular.Carrier.Lift
