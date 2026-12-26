/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowAbsent
public import GsqgSingular.RecoveryEnergyScores

@[expose] public section

/-!
# Initial widths suffice for uniform derivative bounds under survival

A single marked profile without its amplitude is not a member of the
compact set of marked sums. For each derivative order separately, we
multiply this profile by the corresponding power of the initial width
and apply a finite order composition estimate.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter SmoothStability TorusFlow Scales FiniteHistory
open TrialUpdate (Domain box_mem ref_bounds)
open RecoveryEnergy (sample)
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {α b first c C T : ℝ} {K : ℕ → ℝ}

theorem compact_passive_jet {P : Type} {X : Set Smooth} {f g : P → Smooth}
    (ha : 1 < α) (hu : α ≤ 2) (hT : 0 < T) (hk : IsCompact X)
    (hs : ∀ q ∈ X, ExistsThrough α q.val T)
    (hf : ∀ p, f p ∈ X) (B : P → ℝ) (t : P → Icc 0 T) {m : ℕ}
    (h : JetBound m g) :
    JetBound m (fun p => Clock.passiveHistory ha hu (B p) hT (f p,g p) (t p)) := by
  let a : Icc 0 T := ⟨0,left_mem_Icc.mpr hT.le⟩
  let D (p : P) := Clock.displacementHistory ha hu (B p) hT (f p) (t p,a)
  have he (p : P) : Clock.passiveHistory ha hu (B p) hT (f p,g p) (t p) =
      composeDisplacement (D p) (g p) := by
    refine Spatial.ext ?_
    rw [Clock.passiveHistory_eq,Clock.clockPassive_pullback]
    exact congrArg (fun k : Point → Point => (g p).val ∘ k)
      (funext fun z => (Clock.displacementHistory_eq ha hu (B p) hT (f p) (t p) a z).symm)
  simp_rw [he]
  refine h.compose (D := D) ?_ ?_
  · intro i v _
    obtain ⟨M,hm⟩ := Clock.compact_flow_bound ha hu hT hk hs
      ((continuous_jet (i::v)).comp continuous_fst).norm
    refine ⟨M,fun p => ?_⟩
    rw [← Spatial.jet_cons]
    exact hm _ (hf p) (B p) (t p) a
  · intro i v _
    obtain ⟨M,hm⟩ := Clock.compact_flow_bound ha hu hT hk hs
      ((continuous_jet (i::v)).comp continuous_snd).norm
    refine ⟨M,fun p => ?_⟩
    rw [← Spatial.jet_cons]
    exact hm _ (hf p) (B p) (t p) a

theorem compact_scaled_jet {P : Type} {X : Set Smooth} {f g : P → Smooth}
    (ha : 1 < α) (hu : α ≤ 2) (hT : 0 < T) (hk : IsCompact X)
    (hs : ∀ q ∈ X, ExistsThrough α q.val T)
    (hf : ∀ p, f p ∈ X) (B : P → ℝ) (t : P → Icc 0 T)
    {w : P → ℝ} (hw : ∀ p, w p ∈ Ioc (0:ℝ) 1)
    (hg : ∀ p, ∀ v : List Bool, w p ^ v.length * ‖jet v (g p)‖ ≤ K v.length)
    (v : List Bool) :
    ∃ M > 0, ∀ p, w p ^ v.length *
      ‖jet v (Clock.passiveHistory ha hu (B p) hT (f p,g p) (t p))‖ ≤ M := by
  let u (p : P) := Schauder.times (w p ^ v.length) (g p)
  have hu' : JetBound v.length u := by
    intro r hr
    refine ⟨K r.length,fun p => ?_⟩
    unfold u
    rw [Schauder.jet_times,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (hw p).1.le _)]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (hw p).1.le (hw p).2 hr) (norm_nonneg _)).trans (hg p r)
  obtain ⟨M,hM⟩ := compact_passive_jet ha hu hT hk hs hf B t hu' v le_rfl
  refine ⟨max 1 M,zero_lt_one.trans_le (le_max_left _ _),fun p => ?_⟩
  have he : Clock.passiveHistory ha hu (B p) hT (f p,u p) (t p) =
      Schauder.times (w p ^ v.length) (Clock.passiveHistory ha hu (B p) hT (f p,g p) (t p)) :=
    rfl
  have hm : ‖jet v (Clock.passiveHistory ha hu (B p) hT (f p,u p) (t p))‖ ≤ M := hM p
  rw [he,Schauder.jet_times,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (hw p).1.le _)] at hm
  exact hm.trans (le_max_right _ _)

theorem Survives.initial_jets (h : Survives α b first c C K)
    (ha : 1 < α) (hu : α < 2) (hb : 0 < b) (hf : 0 < first) (hf' : first ≤ 1)
    (hc : 0 < c) (v : List Bool) :
    ∃ M > 0, ∀ (B : ℝ) (n : ℕ) (x : Domain α b first c C K)
      (j : ℕ) (s : ℝ), s ∈ Icc 0 (Scales.T b) →
      referenceWidth b first j ^ v.length * ‖jet v (sample ha hu B n x j s)‖ ≤ M := by
  let P := ℝ × ℕ × Domain α b first c C K × ℕ × Icc 0 (Scales.T b)
  let f (p : P) := datum p.2.1 p.2.2.1
  let g (p : P) := Schauder.profile p.2.2.1 p.2.2.2.1
  let r (p : P) := referenceWidth b first p.2.2.2.1
  have hmem (p : P) : f p ∈ candidates α b first c C K :=
    Schauder.assembled_mem (Finset.range (p.2.1+1)) p.2.2.1
  have hg (p : P) (u : List Bool) : r p ^ u.length * ‖jet u (g p)‖ ≤ K u.length :=
    ((box_mem (K := K) (i := p.2.2.2.1) (b := b) hf hf' (g p)).mp (p.2.2.1.1 p.2.2.2.1).property).2.2.2 u
  obtain ⟨M,hM,hh⟩ := compact_scaled_jet ha hu.le (T_pos b)
    (compact_candidates (zero_lt_one.trans ha) hb hf hc C K) h hmem
    (fun p => p.1) (fun p => p.2.2.2.2) (w := r)
    (fun p => ref_bounds hf hf' b p.2.2.2.1) hg v
  refine ⟨M,hM,?_⟩
  intro B n x j s hs
  rw [sample,dite_eq_left hs]
  exact hh (B,n,x,j,⟨s,hs⟩)

end GsqgSingular.OldFlow
end
