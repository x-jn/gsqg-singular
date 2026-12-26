/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.Quotient
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Periodizing a central profile

The profile is supported in the unit square of the lift. Every point
has a neighbourhood where the periodization equals a fixed translate,
including points on the edges of the fundamental square.
-/

noncomputable section
open Set Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.BareTangent
open GsqgSingular.Quotient (project rep project_rep project_lattice project_eq_iff rep_mem
  exists_cell project_quotient)

def copies (S : Set Point) : Set Point := {x | ∃ k, x - lattice k ∈ S}

def fold (f : Field) (x : Point) := f (rep (project x))

variable {S : Set Point} {f : Field} {x y : Point}

theorem copies_closed (h : IsCompact S) : IsClosed (copies S) := by
  have he : copies S = project ⁻¹' (project '' S) := by
    ext z
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨z-lattice k,hk,by rw [map_sub,project_lattice,sub_zero]⟩
    rintro ⟨u,hu,he⟩
    obtain ⟨k,hk⟩ := (project_eq_iff z u).mp he.symm
    exact ⟨k,by rw [hk,sub_sub_cancel]; exact hu⟩
  rw [he]
  exact (h.image project_quotient.continuous).isClosed.preimage project_quotient.continuous

theorem cell_norm (hx : x ∈ cell) : ‖x‖ ≤ π := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_le.mpr ⟨hx.1.1,hx.2.1⟩) (abs_le.mpr ⟨hx.1.2,hx.2.2⟩)

theorem norm_lattice_small {k : Mode} (hk : ‖lattice k‖ < 2*π) : lattice k = 0 := by
  have h (n : ℤ) (hn : |2*π*n| < 2*π) : n = 0 := by
    by_contra hne
    have h₁ : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h₂ : 0 < 2*π := by positivity
    rw [abs_mul, abs_of_pos h₂] at hn
    exact (not_lt_of_ge (le_mul_of_one_le_right h₂.le h₁)) hn
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,max_lt_iff] at hk
  simp [lattice,h k.1 hk.1,h k.2 hk.2]

theorem chart_value (hf : ∀ z, 1 ≤ ‖z‖ → f z = 0)
    (hx : ‖x‖ < π+1) (hy : ‖y‖ < π+1) (he : project x = project y) :
    f x = f y := by
  by_cases h : ‖x-y‖ < 2*π
  · obtain ⟨k,hk⟩ := (project_eq_iff x y).mp he
    rw [← hk] at h
    exact congrArg f (sub_eq_zero.mp (hk.symm.trans (norm_lattice_small h)))
  have ht := norm_sub_le x y
  rw [hf x (by linarith [Real.pi_gt_three]),hf y (by linarith [Real.pi_gt_three])]

theorem fold_periodic (f : Field) : Periodic (fold f) := by
  intro z k
  rw [fold,fold,map_add,project_lattice,add_zero]

theorem fold_cell (hf : ∀ z, 1 ≤ ‖z‖ → f z = 0) (hx : ‖x‖ < π+1) : fold f x = f x :=
  chart_value hf ((cell_norm (rep_mem _)).trans_lt (by linarith)) hx (project_rep _)

theorem fold_even (hf : ∀ z, 1 ≤ ‖z‖ → f z = 0) (he : Function.Even f) :
    Function.Even (fold f) := by
  intro z
  refine (chart_value hf ((cell_norm (rep_mem (project (-z)))).trans_lt (by linarith))
    (y := -rep (project z)) ?_ ?_).trans (he _)
  · rw [norm_neg]
    exact (cell_norm (rep_mem _)).trans_lt (by linarith)
  · rw [project_rep,map_neg,map_neg,project_rep]

theorem fold_local (hf : ∀ z, 1 ≤ ‖z‖ → f z = 0) (x : Point) :
    ∃ k, fold f =ᶠ[𝓝 x] fun z => f (z-lattice k) := by
  obtain ⟨y,hy,k,hk⟩ := exists_cell x
  have hx : ‖x-lattice k‖ < π+1 := by
    rw [hk,add_sub_cancel_right]
    exact (cell_norm hy).trans_lt (by linarith)
  refine ⟨k,?_⟩
  have h : Continuous (fun z : Point => ‖z-lattice k‖) :=
    (continuous_id.sub continuous_const).norm
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds hx)] with z hz
  have he := fold_periodic f (z-lattice k) k
  rw [sub_add_cancel] at he
  exact he.trans (fold_cell hf hz)

theorem fold_regular (hf : ∀ z, 1 ≤ ‖z‖ → f z = 0) (hc : ContDiff ℝ ∞ f) :
    SmoothPeriodic (fold f) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun z => ?_,fold_periodic f⟩
  obtain ⟨k,hk⟩ := fold_local hf z
  exact (hc.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hk

theorem fold_support (hs : IsCompact S) (hf : Function.support f ⊆ S) :
    tsupport (fold f) ⊆ copies S := by
  refine closure_minimal ?_ (copies_closed hs)
  intro x hx
  obtain ⟨k,hk⟩ := (project_eq_iff x _).mp (project_rep (project x)).symm
  exact ⟨k,by rw [hk,sub_sub_cancel]; exact hf hx⟩

end GsqgSingular.BareTangent
