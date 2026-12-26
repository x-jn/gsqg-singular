/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticeClock

@[expose] public section

/-!
# The potential equation and its spatial time-derivative bound

These identities hold at fixed x, also when the normalization ω depends
on time. No derivative of the scale is needed.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet ErrorMode
open WeightedStep (extend extend_on)

variable {a ε : ℝ} {G : Grid} {K : ℝ≥0∞} {W : Weights (Window a)}
    {m n : ℕ} {u u' : Space G K W (domain ε) m} {v v' : Space G K W (domain ε) n}

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 570000

theorem Evolves.add (h : Evolves u v) (h' : Evolves u' v') : Evolves (u+u') (v+v') := by
  intro i s y
  rw [coeff_add v v',add_apply,map_add,add_apply]
  refine ((h i s y).add (h' i s y)).congr_of_mem (fun r hr => ?_) s.property
  rw [extend_on _ hr,coeff_add,add_apply,map_add,Pi.add_apply,extend_on _ hr,extend_on _ hr]

theorem Evolves.sub (h : Evolves u v) (h' : Evolves u' v') : Evolves (u-u') (v-v') := by
  intro i s y
  rw [coeff_sub v v',sub_apply,map_sub,sub_apply]
  refine ((h i s y).sub (h' i s y)).congr_of_mem (fun r hr => ?_) s.property
  rw [extend_on _ hr,coeff_sub,sub_apply,map_sub,Pi.sub_apply,extend_on _ hr,extend_on _ hr]

theorem Evolves.time (ha : a ≤ 0) (h : Evolves u v) (s : Window a)
    (x : ℝ) {y : ℝ} (hy : y ∈ bands ε) :
    HasDerivWithinAt (fun r => graph ha u ((r,x),y)) (graph ha v ((s,x),y)) (Window a) s := by
  have hd : HasDerivWithinAt (fun r => r + -a) 1 (Window a) s :=
    ((hasDerivAt_id' s.val).add_const (-a)).hasDerivWithinAt
  have h₁ := (Time.column_time (h.follows ha) (instant s) x ⟨y,bands_eq_domain ε ▸ hy⟩).comp
    s.val hd (fun r hr => (instant (⟨r,hr⟩ : Window a)).property)
  rw [mul_one] at h₁
  exact h₁

def timeDerivative (a : ℝ) (Z : Event → ℝ) (q : Event) : ℝ :=
  derivWithin (fun r => Z ((r,q.1.2),q.2)) (Window a) q.1.1

theorem Evolves.time_bound (ha : a < 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    (h : Evolves u v) (s : Window a) :
    Estimates.Bounded (Estimates.domain ε) n (2^n * W.w s * ‖v‖)
      (Estimates.rescale (timeDerivative a (graph ha.le u)) s (W.ω s)) := by
  apply (graph_bound ha.le he he' v s).congr
  intro p hp
  exact (h.time ha.le s _ hp.2).derivWithin (uniqueDiffOn_Icc ha _ s.property)

def dx (hn : n+1 ≤ m) : Space G K W (domain ε) m →L[ℂ] Space G K W (domain ε) n :=
  (diff G K W (domain ε) (by omega : 0+n+1 ≤ m)).map

theorem dx_norm (hn : n+1 ≤ m) (u : Space G K W (domain ε) m) :
    ‖dx hn u‖ ≤ ‖u‖ := diff_contract (by omega : 0+n+1 ≤ m) u

theorem dx_coeff (hn : n+1 ≤ m) (u : Space G K W (domain ε) m) (i : ℤ) (s : Window a) :
    coeff (dx hn u) i s = (Complex.I * ↑(W.ω s * G.freq i)) •
      derivativeCLM (domain ε) m (by omega : 0+n ≤ m) (coeff u i s) := by
  rw [dx,diff_coeff,pow_one,mul_comm (G.freq i),mul_comm _ Complex.I]

theorem rebase_dx (hn : n+1 ≤ m) (u : Space G K W (domain ε) m) :
    rebase G K W (domain ε) n (dx hn u) =
      Time.scaledX hn (rebase G K W (domain ε) m u) := by
  apply Weights.eq_of_coeff_ae
  apply atoms_eq.mpr
  intro i
  have he := Capped.ae_iff.mp (Weights.diff_coeff (by omega : 0+n+1 ≤ m)
    (rebase G K W (domain ε) m u)) i
  refine ContinuousMap.ext fun t => ?_
  rw [Time.scaledX,he,rebase_coeff,rebase_coeff,ContinuousMap.comp_apply,dx,diff_coeff]
  rfl

theorem horizontal (ha : a ≤ 0) (hn : n+1 ≤ m)
    (u : Space G K W (domain ε) m) (s : Window a) (x : ℝ) {y : ℝ} (hy : y ∈ bands ε) :
    HasDerivAt (fun r => graph ha u ((s,r),y))
      (graph ha (dx hn u) ((s,x),y) / W.ω s) x := by
  have hd := Time.column_horizontal (neg_nonneg.mpr ha) hn
    (rebase G K W (domain ε) m u) (instant s) x ⟨y,bands_eq_domain ε ▸ hy⟩
  rw [Time.horizontal,projIcc_of_mem _ (instant s).property,← rebase_dx] at hd
  have he : (weights W).ω (instant s) = W.ω s := congrArg W.ω (back_instant _)
  rw [he] at hd
  exact hd

theorem Evolves.potential (ha : a ≤ 0) {hn : n+1 ≤ m} {F : Space G K W (domain ε) m}
    (h : Evolves u (dx hn F)) (s : Window a) (x : ℝ) {y : ℝ} (hy : y ∈ bands ε) :
    HasDerivWithinAt (fun r => graph ha u ((r,x),y))
      (W.ω s * deriv (fun r => graph ha F ((s,r),y)) x) (Window a) s := by
  rw [(horizontal ha hn F s x hy).deriv,mul_div_cancel₀ _ (W.ω_pos s).ne']
  exact h.time ha s x hy

end GsqgSingular.GraphLevel.Lattice
