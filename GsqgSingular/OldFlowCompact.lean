/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowTaylor
public import GsqgSingular.ScalesSummable

@[expose] public section

/-!
# Uniform control on the actual compact family of strip data

The survival assumption is on the entire closed set of finite sums in
the smooth topology. The derivative bound is independent of the number
of profiles, their choice, the cutoff on the clock, and the reading.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter Scales SmoothStability FiniteHistory LayerScale
open TrialUpdate (box Domain)

variable {α b first c C : ℝ} {K : ℕ → ℝ}

def candidates (α b first c C : ℝ) (K : ℕ → ℝ) : Set Smooth :=
  Schauder.family (box b first K) (lower α b first C) (upper α b first c)

theorem compact_candidates (ha : 0 < α) (hb : 0 < b) (hf : 0 < first) (hc : 0 < c)
    (C : ℝ) (K : ℕ → ℝ) : IsCompact (candidates α b first c C K) := by
  refine Schauder.compact_family (fun _ => (lower_pos hf).le) ?_
  intro v
  apply (summable_nat_add_iff 1).mp
  have ha' : 0 < α*c/2 := by positivity
  have hh := (summable_initial_width hb ha' v.length).mul_left (K v.length)
  simpa only [upper,box,referenceWidth,div_eq_mul_inv,← inv_pow,mul_left_comm,
    mul_assoc,mul_comm] using hh

def Survives (α b first c C : ℝ) (K : ℕ → ℝ) : Prop :=
  ∀ f ∈ candidates α b first c C K, ExistsThrough α f.val (T b)

theorem Survives.jets (h : Survives α b first c C K) (ha : 1 < α) (hu : α < 2)
    (hb : 0 < b) (hf : 0 < first) (hc : 0 < c) (N : ℕ) :
    ∃ M > 0, ∀ (n : ℕ) (x : Domain α b first c C K) (B : ℝ),
      ∀ t ∈ Icc 0 (T b), ∀ v : List Bool, v.length = N →
      ‖jet v (Clock.state ha hu.le B (datum n x) t)‖ ≤ M := by
  let F (q : Smooth) : ℝ := ∑ v ∈ GlobalEnergy.words N, ‖jet v q‖
  have hF : Continuous F := continuous_finsetSum _ fun v _ => (continuous_jet v).norm
  obtain ⟨M,hM⟩ := Clock.compact_bound ha hu.le
    (compact_candidates (zero_lt_one.trans ha) hb hf hc C K) h hF
  refine ⟨max 1 M,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro n x B t ht v hv
  have hm : datum n x ∈ candidates α b first c C K :=
    Schauder.assembled_mem (Finset.range (n+1)) x
  refine le_trans ?_ ((hM _ hm B t ht).trans (le_max_right _ _))
  exact Finset.single_le_sum (f := fun u => ‖jet u (Clock.state ha hu.le B (datum n x) t)‖)
    (fun _ _ => norm_nonneg _) (GlobalEnergy.mem_words.mpr hv.le)

theorem failure_of_not_survives (ha : 1 < α) (hu : α < 2)
    (h : ¬ Survives α b first c C K) :
    ∃ f ∈ candidates α b first c C K, ∃ S ≤ T b,
      BlowupAt α S (center f.val) ∧ Function.Even f.val := by
  obtain ⟨f,hf,S,hS,hs⟩ := Outer.extract (F := Smooth.val) ha hu.le (T_pos b)
    (fun f _ => f.regular) h
  exact ⟨f,hf,S,hS,hs,Schauder.family_even hf⟩

end GsqgSingular.OldFlow
end
