/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationPlain
public import GsqgSingular.LateIterationSpace

@[expose] public section

/-!
# Small initial data in both unpriced norms

The early norm may grow by any fixed power of Q. On the late interval
only the ordinary uniform bound is needed. Both time slices include
their common endpoint.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open StripTimes PacketBudget Propagator Real
open scoped LateGraph.Moving

variable {P : Moving} {G : Grid} {K M R C d α : ℝ} {E : Set ℝ} [CompactSpace E]
  {m : ℕ} (S : Moving.Stretch P)

def slices (P : Moving) (M R K k : ℝ) (v : C(P.Time,Jet E m)) :=
  M^m * P.re * P.slice P.I K k v + R^m * P.r₀ * P.slice P.J K k v

theorem slices_nonneg (hM : 1 ≤ M) (hR : 1 ≤ R) (P : Moving) (K k : ℝ)
    (v : C(P.Time,Jet E m)) : 0 ≤ slices P M R K k v :=
  add_nonneg
    (mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hM) _) P.re_pos.le)
      (P.slice_bounds ..).1)
    (mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hR) _) P.rpos.le)
      (P.slice_bounds ..).1)

theorem slice_point (hM : 1 ≤ M) (hR : 1 ≤ R)
    (he : ∀ t : P.Time, t.val ∈ P.I → S.lam t ≤ M)
    (hl : ∀ t : P.Time, t.val ∈ P.J → S.lam t ≤ R)
    (K k : ℝ) (v : C(P.Time,Jet E m)) (t : P.Time) :
    S.plainWork K k v t ≤ slices P M R K k v ∧
    LateLipschitz.multiplier P K k t * Horizontal.A 1 k (v t) ≤ slices P M R K k v := by
  have hp := P.work_nonneg K k v t
  have hk : LateLipschitz.multiplier P K k t * Horizontal.A 1 k (v t) =
      P.allowance t * P.work K k v t := by
    have := P.allowance_pos t
    unfold Moving.work LateLipschitz.multiplier
    field_simp
  rw [hk]
  have hx := P.slice_bounds P.I K k v
  have hy := P.slice_bounds P.J K k v
  have hm : 0 ≤ M^m := pow_nonneg (zero_le_one.trans hM) _
  have hr : 0 ≤ R^m := pow_nonneg (zero_le_one.trans hR) _
  rcases P.cover t with ht|ht
  · have hh : M^m * P.allowance t * P.work K k v t ≤ slices P M R K k v := by
      rw [P.allowance_early ht.2]
      exact (mul_le_mul_of_nonneg_left (hx.2.2 t ht)
        (mul_nonneg hm P.re_pos.le)).trans
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hr P.rpos.le) hy.1))
    exact ⟨(S.plainWork_bound hM K k v t (he t ht)).trans hh,
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (P.allowance_pos _).le
        (one_le_pow₀ hM)) hp).trans hh⟩
  · have hh : R^m * P.allowance t * P.work K k v t ≤ slices P M R K k v :=
      (mul_le_mul (mul_le_mul_of_nonneg_left (allowance_bound P t) hr) (hy.2.2 t ht)
        hp (mul_nonneg hr P.rpos.le)).trans
        (le_add_of_nonneg_left (mul_nonneg (mul_nonneg hm P.re_pos.le) hx.1))
    exact ⟨(S.plainWork_bound hR K k v t (hl t ht)).trans hh,
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (P.allowance_pos _).le
        (one_le_pow₀ hR)) hp).trans hh⟩

theorem initial_small (hM : 1 ≤ M) (hR : 1 ≤ R)
    (he : ∀ t : P.Time, t.val ∈ P.I → S.lam t ≤ M)
    (hl : ∀ t : P.Time, t.val ∈ P.J → S.lam t ≤ R)
    (u : P.Paths G K E m) :
    PlainSmall S u (M^m * P.re * P.sliceMass P.I u + R^m * P.r₀ * P.sliceMass P.J u) := by
  have hs := ((P.slice_summable P.I u).hasSum.mul_left (M^m * P.re)).add
    ((P.slice_summable P.J u).hasSum.mul_left (R^m * P.r₀))
  constructor
  · refine hasSum_le (fun j => ?_) (hasSum_weight _) hs
    rw [S.coeff_toPlain]
    refine S.plainWeight_le (slices_nonneg hM hR P K (G.freq j) (coeff u j)) fun t => ?_
    exact (slice_point S hM hR he hl _ _ _ t).1
  · refine hasSum_le (fun j => ?_) (hasSum_weight _) hs
    rw [external,YoungStrip.Late.normalize_coeff]
    refine Weights.envelope_le _ _ _ (slices_nonneg hM hR P K (G.freq j) (coeff u j)) fun t => ?_
    rw [factor_eq,show (YoungStrip.Late.uniform P.W).w t = 1 from rfl,div_one]
    exact (slice_point S hM hR he hl _ _ _ t).2

theorem seed_room (hd : 0 < d) (hR : 1 ≤ R) (_hC : 0 ≤ C) (b p m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ P : Moving, P.L = nextScale l → P.r₀ = 1 / P.L^78 →
      d * nextScale l ≤ P.h * P.S → ∀ S : Moving.Stretch P,
      (∀ t : P.Time, S.lam t ≤ q l ^ b) →
      (∀ t : P.Time, t.val ∈ P.J → S.lam t ≤ R) →
      ∀ {G : Grid} {K : ℝ} {E : Set ℝ} [CompactSpace E],
      ∀ u : P.Paths G K E m, P.sliceMass P.I u ≤ q l ^ p → P.sliceMass P.J u ≤ C →
      PlainSmall S u (1/128) := by
  filter_upwards [PacketBudget.tendsto_next.eventually_ge_atTop (256 * (R^m * C)),
    precursor_cost hd (by norm_num : (0:ℝ)<1/256) ((b*m+p : ℕ):ℝ) 0] with l hl hq
  rw [Real.rpow_natCast,zero_mul,exp_zero,mul_one] at hq
  intro P hP hr hS S h₁ h₂ G K E hE u hu hv
  have hp := P.Lpos
  have hr' : P.r₀ ≤ 1 := by
    rw [hr]
    exact (div_le_one (pow_pos hp _)).mpr (one_le_pow₀ P.large)
  have hg : P.re ≤ exp (-d * nextScale l) := by
    change P.r₀ * exp (P.h * -P.S) ≤ _
    refine (mul_le_of_le_one_left (exp_pos _).le hr').trans (exp_le_exp.mpr ?_)
    rw [mul_neg,neg_mul]
    exact neg_le_neg hS
  have hQ := q_pos l
  have hR₀ := zero_le_one.trans hR
  refine (initial_small S (one_le_pow₀ (q_ge_one l)) hR (fun t _ => h₁ t) h₂ u).mono ?_
  have hI : (q l ^ b)^m * P.re * P.sliceMass P.I u ≤ 1/256 := by
    refine (mul_le_mul_of_nonneg_left hu (mul_nonneg (by positivity) P.re_pos.le)).trans ?_
    rw [mul_right_comm,← pow_mul,← pow_add]
    exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans hq
  have hJ : R^m * P.r₀ * P.sliceMass P.J u ≤ 1/256 := by
    refine (mul_le_mul_of_nonneg_left hv (mul_nonneg (by positivity) P.rpos.le)).trans ?_
    rw [hr,mul_right_comm,mul_one_div,div_le_div_iff₀ (pow_pos hp _) (by norm_num : (0:ℝ)<256)]
    rw [← hP] at hl
    linarith only [hl,le_self_pow₀ P.large (by norm_num : 78 ≠ 0)]
  linarith only [hI,hJ]

end GsqgSingular.LateIteration
