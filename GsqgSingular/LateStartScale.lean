/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartSeries
public import GsqgSingular.LateAnalyticDefs

@[expose] public section

/-!
# Normalizing the time weight by its maximum on a closed interval

On the early interval the maximum is the edge amplitude. On the
late interval it is the terminal amplitude. Every output uses exactly
one such factor, no matter how large the arity of the graph symbol.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 750000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

structure Window (P : Moving) (U : Set ℝ) (R : ℝ) extends Clip P U where
  pos : 0 < R
  cap : ∀ t : P.Time, (t:ℝ) ∈ U → P.allowance t ≤ R

namespace Window
variable (P : Moving)

def early : Window P P.I P.re where
  toClip := Clip.early P
  pos := P.re_pos
  cap _ ht := (P.allowance_early ht.2).le

def late : Window P P.J P.r₀ where
  toClip := Clip.late P
  pos := P.rpos
  cap t ht := by
    rw [P.allowance_late ht.1]
    exact (P.r_mono t.property.2).trans_eq (by simp [Moving.r, Propagator.amplitude])

variable {P} {U : Set ℝ} {R L : ℝ} (c : Window P U R) (S : P.Stretch)
  {E : Set ℝ} [CompactSpace E] {m : ℕ} {G : Grid} {K : ℝ}

def W : Weights P.Time :=
  { c.weights S.plain with
    w := ⟨fun t => P.allowance (c.time t) / R,
      (P.W.w.continuous.comp c.time.continuous).div_const R⟩
    w_pos := fun _ => div_pos (P.allowance_pos _) c.pos }

theorem w_le (t : P.Time) : (c.W S).w t ≤ 1 :=
  (div_le_one c.pos).mpr (c.cap _ (c.inside t))

theorem cap_cost (hL : 1 ≤ L) (hu : ∀ t : P.Time, (t:ℝ) ∈ U → S.lam t ≤ L)
    (K k : ℝ) (v : C(P.Time,Jet E m)) :
    weight (c.W S) (ENNReal.ofReal K) k (c.pre E m v) ≤
      (L^m * R) * P.slice U K k v := by
  have he := (P.slice_bounds U K k v)
  have h₀ := c.pos
  have hl := zero_lt_one.trans_le hL
  refine Weights.envelope_le _ _ _ (mul_nonneg (by positivity) he.1) fun t => ?_
  have h := S.plainWork_bound hL K k v (c.time t) (hu _ (c.inside t))
  have hp := P.allowance_pos (c.time t)
  rw [factor_eq]
  change Real.exp (P.radius (c.time t) * _) / (P.allowance (c.time t) / R) *
    A (S.lam (c.time t)) k (v (c.time t)) ≤ _
  have hb := mul_le_mul_of_nonneg_left (he.2.2 _ (c.inside t)) (show 0 ≤ L^m * R by positivity)
  refine le_trans ?_ hb
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right h (show 0 ≤ R / P.allowance (c.time t)
    by positivity)).trans_eq ?_)
  · unfold Moving.Stretch.plainWork
    exact le_of_eq (by field_simp)
  · field_simp


def transfer (G : Grid) (K : ℝ) (E : Set ℝ) [CompactSpace E] (m : ℕ) :
    Transform G (ENNReal.ofReal K) (ENNReal.ofReal K) P.W (c.W S) E m m where
  symbol _ := c.pre E m
  cost := S.maxScale^m * R
  nonneg := mul_nonneg (pow_nonneg S.nonneg _) c.pos.le
  bound _ u := (c.cap_cost S S.large (fun t _ => S.upper t) K _ u).trans
    (mul_le_mul_of_nonneg_left (P.slice_bounds ..).2.1
      (mul_nonneg (pow_nonneg S.nonneg _) c.pos.le))

abbrev view : P.Paths G K E m →L[ℂ] Space G (ENNReal.ofReal K) (c.W S) E m :=
  (c.transfer S G K E m).map

theorem coeff_view (u : P.Paths G K E m) (j : ℤ) (t : P.Time) :
    coeff (c.view S u) j t = coeff u j (c.time t) := by
  unfold view
  rw [Transform.coefficient]
  rfl

theorem view_le (hL : 1 ≤ L) (hu : ∀ t : P.Time, (t:ℝ) ∈ U → S.lam t ≤ L)
    (u : P.Paths G K E m) : ‖c.view S u‖ ≤ L^m * R * P.sliceMass U u := by
  refine hasSum_le (fun j => ?_) (hasSum_weight _) ((P.slice_summable U u).hasSum.mul_left _)
  unfold view
  rw [Transform.coefficient]
  exact c.cap_cost S hL hu K _ _

theorem cost_cap (hL : 1 ≤ L) (hd : ∀ t : P.Time, (t:ℝ) ∈ U → 1 ≤ L * S.lam t)
    (K k : ℝ) (v : C(P.Time,Jet E m)) :
    P.slice U K k v ≤ L^m / R * weight (c.W S) (ENNReal.ofReal K) k (c.pre E m v) := by
  have h₀ := c.pos
  have hl := zero_lt_one.trans_le hL
  refine P.slice_le (mul_nonneg (by positivity) (weight_nonneg ..)) fun t ht => ?_
  have hb := (atFreq (c.W S) (ENNReal.ofReal K) k).le_envelope k (c.pre E m v) t
  rw [factor_eq] at hb
  change Real.exp (P.radius (c.time t) * _) / (P.allowance (c.time t) / R) *
    A (S.lam (c.time t)) k (v (c.time t)) ≤ _ at hb
  rw [c.fixed t ht] at hb
  have hp := P.allowance_pos t
  refine (S.work_plain_bound hL K k v t (hd _ ht)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (show 0 ≤ L^m / R by positivity))
  unfold Moving.Stretch.plainWork
  exact le_of_eq (by field_simp)


theorem le_view (hL : 1 ≤ L) (hd : ∀ t : P.Time, (t:ℝ) ∈ U → 1 ≤ L * S.lam t)
    (u : P.Paths G K E m) : P.sliceMass U u ≤ L^m / R * ‖c.view S u‖ := by
  refine hasSum_le (fun j => ?_) (P.slice_summable U u).hasSum ((hasSum_weight _).mul_left _)
  unfold view
  rw [Transform.coefficient]
  exact c.cost_cap S hL hd K _ _

abbrev ordinary : P.Paths G K E m →L[ℂ] Space G (ENNReal.ofReal K) (c.weights S.plain) E m :=
  (c.pull G (ENNReal.ofReal K) S.plain E m).map.comp S.toPlain

theorem ordinary_coeff (u : P.Paths G K E m) (j : ℤ) (t : P.Time) :
    coeff (c.ordinary S u) j t = coeff u j (c.time t) := by
  change coeff (c.toClip.apply (S.toPlain u)) j t = _
  rw [Clip.coeff_apply,S.coeff_toPlain]

theorem ordinary_le (u : P.Paths G K E m) : ‖c.ordinary S u‖ ≤ ‖S.toPlain u‖ :=
  c.toClip.apply_le _

theorem ordinary_le_view (u : P.Paths G K E m) : ‖c.ordinary S u‖ ≤ ‖c.view S u‖ := by
  refine hasSum_le (fun j => ?_) (hasSum_weight _) (hasSum_weight _)
  refine Weights.envelope_le _ _ _ (weight_nonneg ..) fun t => ?_
  have h := (atFreq (c.W S) (ENNReal.ofReal K) (G.freq j)).le_envelope (G.freq j)
    (coeff (c.view S u) j) t
  rw [factor_eq,coeff_view] at h
  rw [factor_eq,ordinary_coeff]
  refine le_trans ?_ h
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (Real.exp_pos _).le
    ((c.W S).w_pos t) (c.w_le S t)) (A_nonneg (S.pos _).le _ _)

def multiplier : C(P.Time,ℂ) := reciprocal (c.W S).w (c.W S).w_pos

theorem clock_norm_eq (u : P.Paths G K E m) :
    ‖(clock G (ENNReal.ofReal K) (c.weights S.plain) E m (c.multiplier S)).map
      (c.ordinary S u)‖ = ‖c.view S u‖ := by
  rw [multiplier,clock_norm,Capped.norm_eq]
  refine tsum_congr fun j => iSup_congr fun t => ?_
  rw [ordinary_coeff,coeff_view,show (c.weights S.plain).w t = 1 from rfl, one_mul]
  rfl


theorem cover (u : P.Paths G K E m) :
    ‖S.toPlain u‖ ≤ ‖(early P).ordinary S u‖ + ‖(late P).ordinary S u‖ := by
  refine hasSum_le (fun j => ?_) (hasSum_weight _) ((hasSum_weight _).add (hasSum_weight _))
  refine Weights.envelope_le _ _ _ (add_nonneg (weight_nonneg ..) (weight_nonneg ..)) fun t => ?_
  rw [factor_eq,S.coeff_toPlain]
  have h (U : Set ℝ) (R : ℝ) (d : Window P U R) (ht : (t:ℝ) ∈ U) :
      Real.exp (S.plain.ρ t * height (ENNReal.ofReal K) (G.freq j)) / S.plain.w t *
        A (S.lam t) (G.freq j) (coeff u j t) ≤
      weight (d.weights S.plain) (ENNReal.ofReal K) (G.freq j) (coeff (d.ordinary S u) j) := by
    have hb := (atFreq (d.weights S.plain) (ENNReal.ofReal K) (G.freq j)).le_envelope
      (G.freq j) (coeff (d.ordinary S u) j) t
    rw [factor_eq,ordinary_coeff] at hb
    change Real.exp (S.plain.ρ (d.time t) * _) / S.plain.w (d.time t) *
      A (S.lam (d.time t)) _ (coeff u j (d.time t)) ≤ _ at hb
    rwa [d.fixed t ht] at hb
  rcases P.cover t with ht|ht
  · exact (h _ _ (early P) ht).trans (le_add_of_nonneg_right (weight_nonneg ..))
  · exact (h _ _ (late P) ht).trans (le_add_of_nonneg_left (weight_nonneg ..))

theorem clock_view (β : C(P.Time,ℂ)) (u : P.Paths G K E m) :
    c.view S ((clock G (ENNReal.ofReal K) P.W E m β).map u) =
      (clock G (ENNReal.ofReal K) (c.W S) E m (β.comp c.time)).map (c.view S u) := by
  refine Capped.ext fun j => ContinuousMap.ext fun t => ?_
  rw [coeff_view,clock_coeff,clock_coeff,coeff_view]
  rfl

end Window
end GsqgSingular.LateStart
