/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalScalar
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
# A causal retraction for trace-free matrix paths

The norm here is the entrywise maximum. The three free entries are
projected independently and the final diagonal entry is reconstructed.
No extra factor is incurred in either Lipschitz estimate.
-/

noncomputable section

open Set
open scoped NNReal Matrix.Norms.Elementwise
namespace GsqgSingular.Causal

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev MatPath (T : ℝ) := C(Time T, Mat)

variable {T : ℝ} {a b : Time T} {R L : ℝ≥0} {F G : MatPath T} {d : ℝ}

def entry (F : MatPath T) (i j : Fin 2) : Scalar T :=
  ⟨fun t => F t i j, F.continuous.matrix_elem i j⟩

private theorem entry_dist (A B : Mat) (i j : Fin 2) :
    dist (A i j) (B i j) ≤ dist A B := by
  rw [dist_eq_norm_sub, dist_eq_norm_sub]
  exact Matrix.norm_apply_le_norm (i := i) (j := j) (A - B)

private theorem mat_dist {A B : Mat} (h : ∀ i j, dist (A i j) (B i j) ≤ d) :
    dist A B ≤ d := by
  rw [dist_eq_norm_sub]
  refine (Matrix.norm_le_iff (dist_nonneg.trans (h 0 0))).mpr ?_
  intro i j
  rw [Matrix.sub_apply, ← dist_eq_norm_sub]
  exact h i j

/-- The closing diagonal is determined entirely by the first entry. -/
def component (a : Time T) (R L : ℝ≥0) (F : MatPath T) (i j : Fin 2) : Scalar T :=
  if i = 1 ∧ j = 1 then -project a R L (entry F 0 0)
  else project a R L (entry F i j)

def matrix (a : Time T) (R L : ℝ≥0) (F : MatPath T) : MatPath T :=
  ⟨fun t => Matrix.of fun i j => component a R L F i j t,
   continuous_matrix fun i j => (component a R L F i j).continuous⟩

theorem matrix_trace (a : Time T) (R L : ℝ≥0) (F : MatPath T) (t : Time T) :
    (matrix a R L F t).trace = 0 := by
  rw [Matrix.trace_fin_two]
  change component a R L F 0 0 t + component a R L F 1 1 t = 0
  simp [component]

theorem matrix_bounded (a : Time T) (R L : ℝ≥0) (F : MatPath T) (t : Time T) :
    ‖matrix a R L F t‖ ≤ R := by
  refine (Matrix.norm_le_iff R.coe_nonneg).mpr ?_
  intro i j
  change ‖component a R L F i j t‖ ≤ _
  rw [Real.norm_eq_abs]
  by_cases h : i = 1 ∧ j = 1
  · simpa only [component, ite_eq_left h, neg_apply, abs_neg] using
      project_bounded a R L (entry F 0 0) t
  · rw [component, ite_eq_right h]
    exact project_bounded a R L (entry F i j) t

private theorem matrix_compare {s t : Time T}
    (h : ∀ i j, dist (project a R L (entry F i j) s) (project a R L (entry G i j) t) ≤ d) :
    dist (matrix a R L F s) (matrix a R L G t) ≤ d := by
  apply mat_dist
  intro i j
  change dist (component a R L F i j s) (component a R L G i j t) ≤ _
  by_cases he : i = 1 ∧ j = 1
  · simpa only [component, ite_eq_left he, neg_apply, dist_neg_neg] using h 0 0
  · simpa only [component, ite_eq_right he] using h i j

theorem matrix_lipschitz (a : Time T) (R L : ℝ≥0) (F : MatPath T) :
    LipschitzOnWith L (matrix a R L F) (Ici a) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => matrix_compare ?_
  exact fun i j => (project_lipschitz a R L (entry F i j)).dist_le_mul s hs t ht

theorem matrix_stable (a : Time T) (R L : ℝ≥0) :
    PrefixStable (matrix a R L) := by
  intro t d F G h
  refine matrix_compare fun i j => project_stable a R L ?_
  exact fun s hs => (entry_dist (F s) (G s) i j).trans (h s hs)

/-- Use the uniform metric induced by the entrywise maximum. -/
scoped instance pathMetric (T : ℝ) : MetricSpace (MatPath T) :=
  ContinuousMap.instMetricSpace (Time T) (β := Mat)

theorem matrix_nonexpansive (a : Time T) (R L : ℝ≥0) :
    LipschitzWith 1 (matrix a R L) :=
  (matrix_stable a R L).nonexpansive

theorem matrix_continuous (a : Time T) (R L : ℝ≥0) :
    Continuous (matrix a R L) :=
  (matrix_nonexpansive a R L).continuous

theorem matrix_causal (a : Time T) (R L : ℝ≥0) (h : EqOn F G (Iic b)) :
    EqOn (matrix a R L F) (matrix a R L G) (Iic b) :=
  (matrix_stable a R L).causal h

/-- Recovery assumes the input constraints only up to the chosen time.
For a prefix ending before `a` the Lipschitz hypothesis is vacuous. -/
theorem matrix_fixed (htr : ∀ t ≤ b, (F t).trace = 0) (hR : ∀ t ≤ b, ‖F t‖ ≤ R)
    (hL : LipschitzOnWith L F (Icc a b)) :
    EqOn (matrix a R L F) F (Iic b) := by
  have h (i j) : EqOn (project a R L (entry F i j)) (entry F i j) (Iic b) := by
    apply project_fixed
    · intro t ht
      rw [← Real.norm_eq_abs]
      exact (Matrix.norm_apply_le_norm (i := i) (j := j) (F t)).trans (hR t ht)
    · refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
      exact (entry_dist (F s) (F t) i j).trans (hL.dist_le_mul s hs t ht)
  intro t ht
  apply Matrix.ext
  intro i j
  change component a R L F i j t = F t i j
  by_cases he : i = 1 ∧ j = 1
  · rw [component, ite_eq_left he, neg_apply, h 0 0 ht, he.1, he.2]
    change -(F t 0 0) = F t 1 1
    have hz := htr t ht
    rw [Matrix.trace_fin_two] at hz
    linarith only [hz]
  · rw [component, ite_eq_right he]
    exact h i j ht

theorem matrix_idempotent (a : Time T) (R L : ℝ≥0)
    (F : MatPath T) :
    matrix a R L (matrix a R L F) = matrix a R L F := by
  apply ContinuousMap.ext
  intro t
  exact matrix_fixed (b := t) (fun s _ => matrix_trace a R L F s)
    (fun s _ => matrix_bounded a R L F s)
    ((matrix_lipschitz a R L F).mono Icc_subset_Ici_self) (mem_Iic.mpr le_rfl)

end GsqgSingular.Causal
