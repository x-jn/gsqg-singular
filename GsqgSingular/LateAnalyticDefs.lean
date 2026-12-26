/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphStretch
public import GsqgSingular.LateGraphWork
public import GsqgSingular.Horizontal.LatticeGraph

@[expose] public section

/-!
# Physical graph nonlinearity on the moving lattice

The physical polynomial scale replaces the unit scale. Both changes
of norm preserve every integer coefficient including zero.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 720000
open Set
open scoped ENNReal
namespace GsqgSingular.LateGraph.Moving.Stretch
open Horizontal Horizontal.VerticalJet Horizontal.Capped

variable {P : Moving} (S : Stretch P) {G : Grid} {K ε : ℝ}
    {E : Set ℝ} [CompactSpace E] {m : ℕ}

def plain : Weights P.Time :=
  { S.weights with w := 1, w_pos := fun _ => zero_lt_one }

theorem plain_le (t : P.Time) : S.plain.w t ≤ 1 := le_rfl

abbrev Plain (G : Grid) (K : ℝ) (E : Set ℝ) [CompactSpace E] (m : ℕ) :=
  Space G (ENNReal.ofReal K) S.plain E m

def plainWork (K k : ℝ) (u : C(P.Time,Jet E m)) (t : P.Time) :=
  Real.exp (P.radius t * height (ENNReal.ofReal K) k) * A (S.lam t) k (u t)

theorem plainWork_le (K k : ℝ) (u : C(P.Time,Jet E m)) (t : P.Time) :
    S.plainWork K k u t ≤ weight S.plain (ENNReal.ofReal K) k u := by
  have ht := (atFreq S.plain (ENNReal.ofReal K) k).le_envelope k u t
  rw [factor_eq, show S.plain.w t = 1 from rfl, div_one] at ht
  exact ht

theorem plainWeight_le {k b : ℝ} {u : C(P.Time,Jet E m)}
    (hb : 0 ≤ b) (ht : ∀ t, S.plainWork K k u t ≤ b) :
    weight S.plain (ENNReal.ofReal K) k u ≤ b := by
  refine Weights.envelope_le _ _ _ hb (fun t => ?_)
  rw [factor_eq, show S.plain.w t = 1 from rfl, div_one]
  exact ht t

theorem plainWork_bound {R : ℝ} (hR : 1 ≤ R)
    (K k : ℝ) (u : C(P.Time,Jet E m)) (t : P.Time) (ht : S.lam t ≤ R) :
    S.plainWork K k u t ≤ R^m * P.allowance t * P.work K k u t := by
  have hw := P.allowance_pos t
  have ha := A_compare hR (S.pos t).le zero_le_one (show S.lam t ≤ R * 1 by
    rw [mul_one]; exact ht) k (u t)
  unfold plainWork work
  refine (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans_eq ?_
  field_simp

theorem work_plain_bound {R : ℝ} (hR : 1 ≤ R)
    (K k : ℝ) (u : C(P.Time,Jet E m)) (t : P.Time) (ht : 1 ≤ R * S.lam t) :
    P.work K k u t ≤ R^m / P.allowance t * S.plainWork K k u t := by
  have ha := A_compare hR zero_le_one (S.pos t).le ht k (u t)
  unfold plainWork work
  refine (mul_le_mul_of_nonneg_left ha
    (div_nonneg (Real.exp_pos _).le (P.allowance_pos t).le)).trans_eq ?_
  ring

theorem plain_weight_bound (K k : ℝ) (u : C(P.Time,Jet E m)) :
    weight S.plain (ENNReal.ofReal K) k u ≤
      (S.maxScale^m * P.r 0) * weight P.W (ENNReal.ofReal K) k u := by
  have hp := pow_nonneg S.nonneg m
  refine S.plainWeight_le (mul_nonneg (mul_nonneg hp (P.r_pos 0).le)
    (weight_nonneg ..)) fun t => ?_
  refine (S.plainWork_bound S.large K k u t (S.upper t)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (P.r_mono (max_le t.property.2 (neg_nonpos.mpr P.Spos.le))) hp)
    (P.work_le ..) (P.work_nonneg ..) (mul_nonneg hp (P.r_pos _).le)

theorem moving_weight_bound (K k : ℝ) (u : C(P.Time,Jet E m)) :
    weight P.W (ENNReal.ofReal K) k u ≤
      (S.maxScale^m / P.re) * weight S.plain (ENNReal.ofReal K) k u := by
  have hp := pow_nonneg S.nonneg m
  have hr := div_nonneg hp P.re_pos.le
  refine P.weight_le (mul_nonneg hr (weight_nonneg ..)) fun t => ?_
  refine (S.work_plain_bound S.large K k u t (S.lower t)).trans ?_
  exact mul_le_mul (div_le_div_of_nonneg_left hp P.re_pos
    (P.r_mono (le_max_right _ _))) (S.plainWork_le ..)
    (mul_nonneg (Real.exp_pos _).le (A_nonneg (S.pos t).le _ _)) hr

def promote (G : Grid) (K : ℝ) (E : Set ℝ) [CompactSpace E] (m : ℕ) :
    Transform G (ENNReal.ofReal K) (ENNReal.ofReal K) P.W S.plain E m m where
  symbol _ := LinearMap.id
  cost := S.maxScale^m * P.r 0
  nonneg := mul_nonneg (pow_nonneg S.nonneg _) (P.r_pos _).le
  bound j u := S.plain_weight_bound K (G.freq j) u

def reduce (G : Grid) (K : ℝ) (E : Set ℝ) [CompactSpace E] (m : ℕ) :
    Transform G (ENNReal.ofReal K) (ENNReal.ofReal K) S.plain P.W E m m where
  symbol _ := LinearMap.id
  cost := S.maxScale^m / P.re
  nonneg := div_nonneg (pow_nonneg S.nonneg _) P.re_pos.le
  bound j u := S.moving_weight_bound K (G.freq j) u

def toPlain : P.Paths G K E m →L[ℂ] S.Plain G K E m := (S.promote G K E m).map

def ofPlain : S.Plain G K E m →L[ℂ] P.Paths G K E m := (S.reduce G K E m).map

@[simp] theorem coeff_toPlain (u : P.Paths G K E m) (j : ℤ) :
    coeff (S.toPlain u) j = coeff u j := (S.promote G K E m).coefficient u j

@[simp] theorem coeff_ofPlain (u : S.Plain G K E m) (j : ℤ) :
    coeff (S.ofPlain u) j = coeff u j := (S.reduce G K E m).coefficient u j

@[simp] theorem toPlain_ofPlain (u : S.Plain G K E m) :
    S.toPlain (S.ofPlain u) = u := Capped.ext fun j => by rw [coeff_toPlain,coeff_ofPlain]

@[simp] theorem ofPlain_toPlain (u : P.Paths G K E m) :
    S.ofPlain (S.toPlain u) = u := Capped.ext fun j => by rw [coeff_ofPlain,coeff_toPlain]

theorem norm_toPlain (u : P.Paths G K E m) :
    ‖S.toPlain u‖ ≤ S.maxScale^m * P.r 0 * ‖u‖ := (S.promote G K E m).bound_apply u

theorem norm_ofPlain (u : S.Plain G K E m) :
    ‖S.ofPlain u‖ ≤ S.maxScale^m / P.re * ‖u‖ := (S.reduce G K E m).bound_apply u

variable (D : KernelData ε m)

def Q (u : P.Paths G K (domain ε) m) : P.Paths G K (domain ε) m :=
  S.ofPlain (((graph G S.plain D S.plain_le).nonlinear (ENNReal.ofReal K)).sum (S.toPlain u))

theorem toPlain_Q (u : P.Paths G K (domain ε) m) :
    S.toPlain (S.Q D u) =
      ((graph G S.plain D S.plain_le).nonlinear (ENNReal.ofReal K)).sum (S.toPlain u) :=
  S.toPlain_ofPlain _

theorem coeff_Q (u : P.Paths G K (domain ε) m) (j : ℤ) :
    coeff (S.Q D u) j =
      coeff (((graph G S.plain D S.plain_le).nonlinear (ENNReal.ofReal K)).sum
        (S.toPlain u)) j := S.coeff_ofPlain _ j

/-- The term indexed by n has arity n + 2. -/
def Qterm (n : ℕ) (u : Fin (n+2) → P.Paths G K (domain ε) m) :
    P.Paths G K (domain ε) m :=
  S.ofPlain (((graph G S.plain D S.plain_le).family (n+1)).operator (ENNReal.ofReal K)
    (fun i => S.toPlain (u i)))

theorem Q_hasSum {u : P.Paths G K (domain ε) m} (hu : 8 * ‖S.toPlain u‖ < 1) :
    HasSum (fun n => S.Qterm D n (fun _ => u)) (S.Q D u) := by
  let F := graph G S.plain D S.plain_le
  have h := (hasSum_nat_add_iff' 2).mpr ((F.nonlinear (ENNReal.ofReal K)).hasSum
    (x := S.toPlain u) (by simpa using (F.nonlinear_bounds _).in_radius hu))
  simp [Finset.sum_range_succ, Expansion.nonlinear] at h
  exact S.ofPlain.hasSum h

theorem Q_sub_hasSum {u v : P.Paths G K (domain ε) m}
    (hu : 8 * ‖S.toPlain u‖ < 1) (hv : 8 * ‖S.toPlain v‖ < 1) :
    HasSum (fun n => S.Qterm D n (fun _ => u) - S.Qterm D n (fun _ => v))
      (S.Q D u - S.Q D v) :=
  (S.Q_hasSum D hu).sub (S.Q_hasSum D hv)

end GsqgSingular.LateGraph.Moving.Stretch
