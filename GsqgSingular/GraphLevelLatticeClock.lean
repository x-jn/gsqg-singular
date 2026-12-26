/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticePull
public import GsqgSingular.GraphLevelResponseSpatial
public import GsqgSingular.Horizontal.LatticeDiff
public import GsqgSingular.WeightedStepSource

@[expose] public section

/-!
# From the capped moving lattice to a graph in the clock s

The interval [a,0] is translated by −a. Dropping the exponential
factor permits use of the same physical synthesis at any cap, including
zero. The time equation is checked on each atom and all labels.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open ErrorMode
open WeightedStep (extend extend_on)

abbrev Window (a : ℝ) := Icc a (0:ℝ)

variable {a ε : ℝ} {G : Grid} {K : ℝ≥0∞} {W : Weights (Window a)}
    {E : Set ℝ} [CompactSpace E] {m n : ℕ}

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 550000

theorem back_mem {t : ℝ} (ht : t ∈ Time.J (-a)) : t+a ∈ Window a :=
  ⟨le_add_of_nonneg_left ht.1,by linarith [ht.2]⟩

def back (a : ℝ) : C(Time.J (-a),Window a) :=
  ⟨fun t => ⟨t.val+a,back_mem t.property⟩,
    (continuous_subtypeVal.add continuous_const).subtype_mk _⟩

def instant (s : Window a) : Time.J (-a) :=
  ⟨s.val + -a,by constructor <;> linarith [s.property.1,s.property.2]⟩

@[simp] theorem back_instant (s : Window a) : back a (instant s) = s :=
  Subtype.ext (neg_add_cancel_right s.val a)

def weights (W : Weights (Window a)) := removeRadius (pullWeights W (back a))

def rebase (G : Grid) (K : ℝ≥0∞) (W : Weights (Window a)) (E : Set ℝ) [CompactSpace E]
    (m : ℕ) : Space G K W E m →L[ℂ] (weights W).Space G.measure E m :=
  (plain G K (pullWeights W (back a)) E m).comp (pull (back a))

theorem rebase_coeff (u : Space G K W E m) (i : ℤ) :
    Weights.coeff (rebase G K W E m u) (G.freq i) = (coeff u i).comp (back a) :=
  (plain_coeff (pull (back a) u) i).trans (pull_coeff _ _ _)

theorem rebase_norm (u : Space G K W E m) : ‖rebase G K W E m u‖ ≤ ‖u‖ :=
  (extension_norm (fun k v => removeRadius_le (pullWeights W (back a)) K k v)
    (pull (back a) u)).trans (pull_contracts _ _)

def graph (ha : a ≤ 0) (u : Space G K W (domain ε) m) : Event → ℝ :=
  Time.shifted (-a) (Time.column (neg_nonneg.mpr ha) (rebase G K W (domain ε) m u) 0)

theorem graph_eq (ha : a ≤ 0) (u : Space G K W (domain ε) m) (s : Window a) (x y : ℝ) :
    graph ha u ((s,x),y) = (value 0 (synth G K W (domain ε) m x s u) y).re := by
  let U := pull (back a) u
  change (value 0 (StarProduct.synth G.measure
    (Weights.coeff (plain G K (pullWeights W (back a)) (domain ε) m U))
    x (projIcc 0 (-a) (neg_nonneg.mpr ha) (instant s))) y).re = _
  rw [projIcc_of_mem _ (instant s).property,synth_plain]
  unfold U
  rw [synth_pull,back_instant]

def Evolves (u : Space G K W (domain ε) m) (v : Space G K W (domain ε) n) : Prop :=
  ∀ (i : ℤ) (s : Window a) (y : domain ε),
    HasDerivWithinAt (fun r => coordCLM (domain ε) m 0 y (extend (coeff u i) r))
      (coord (domain ε) n 0 (coeff v i s) y) (Window a) s

variable {u : Space G K W (domain ε) m} {v : Space G K W (domain ε) n}

theorem Evolves.follows (ha : a ≤ 0) (he : Evolves u v) :
    Time.Follows (neg_nonneg.mpr ha) (rebase G K W (domain ε) m u)
      (rebase G K W (domain ε) n v) := by
  apply Capped.ae_iff.mpr
  intro i t y
  have h₁ : HasDerivWithinAt (fun r => r+a) 1 (Time.J (-a)) t :=
    ((hasDerivAt_id' t.val).add_const a).hasDerivWithinAt
  have hd := (he i (back a t) y).scomp (h := fun r : ℝ => r+a) t.val h₁ (fun _ h => back_mem h)
  rw [one_smul] at hd
  rw [Time.read_mem,rebase_coeff,rebase_coeff]
  refine hd.congr_of_mem (fun r hr => ?_) t.property
  simp only [Time.read,projIcc_of_mem _ hr,Function.comp_apply,extend_on _ (back_mem hr)]
  rfl

theorem Evolves.joint (ha : a < 0) (he : 0 < ε) (he' : ε ≤ 1/10) (hm : 0 < m)
    (h : Evolves u v) : ContDiffOn ℝ 1 (graph ha.le u) (shape (Window a) (bands ε)) := by
  have hd := Time.shifted_regular (Time.joint (neg_pos.mpr ha) he he' hm (h.follows ha.le))
  rw [neg_neg] at hd
  exact hd

theorem graph_bound (ha : a ≤ 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    (u : Space G K W (domain ε) m) (s : Window a) :
    Estimates.Bounded (Estimates.domain ε) m (2^m * W.w s * ‖u‖)
      (Estimates.rescale (graph ha u) s (W.ω s)) := by
  have hd := Time.rescaled_bound (neg_nonneg.mpr ha) he he'
    (rebase G K W (domain ε) m u) (instant s)
  change Estimates.Bounded (Estimates.domain ε) m
    (2^m * W.w (back a (instant s)) * ‖rebase G K W (domain ε) m u‖)
    (Estimates.rescale (graph ha u) s (W.ω (back a (instant s)))) at hd
  rw [back_instant] at hd
  exact hd.enlarge (mul_le_mul_of_nonneg_left (rebase_norm _)
    (mul_nonneg (by positivity) (W.w_pos s).le))

end GsqgSingular.GraphLevel.Lattice
