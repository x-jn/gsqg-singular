/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.SchauderProfiles

@[expose] public section

/-!
# Conditional reduction to continuous finite assignments

We prove compactness of the smooth closure of all finite superpositions under
a summability condition on the given spatial derivative bounds. A separate
dynamical input is needed to apply the reduction. It must give continuous
assignments whose surviving fixed points exhibit arbitrarily large values of
the Wiener seminorm along the actual solution. No such assignments are asserted
here. Empty sets of surviving trials are allowed.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Schauder
open SmoothStability

variable {ι : Type*} {W : ι → Window} {lo hi : ι → ℝ}

theorem jet_assembled (w : List Bool) (s : Finset ι) (z : Trials W lo hi) :
    jet w (assembled s z) = ∑ i ∈ s, amplitude z i • jet w (profile z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : assembled ∅ z = times 0 (assembled ∅ z) :=
      Spatial.ext (by simp [assembled, times])
    exact (congrArg (jet w) he).trans (by rw [jet_times, zero_smul, Finset.sum_empty])
  | @insert i s h ih =>
    have he : assembled (insert i s) z =
        Spatial.sum (times (amplitude z i) (profile z i)) (assembled s z) :=
      Spatial.ext (funext fun x => by simp only [Spatial.sum, times, assembled, Finset.sum_insert h])
    rw [he, Spatial.jet_sum, jet_times, ih, Finset.sum_insert h]

theorem assembled_bound (hlo : 0 ≤ lo) (w : List Bool)
    (hs : Summable (fun i => hi i * (W i).cap w)) (s : Finset ι) (z : Trials W lo hi) :
    ‖jet w (assembled s z)‖ ≤ ∑' i, hi i * (W i).cap w := by
  have hj (i : ι) : ‖jet w (profile z i)‖ ≤ (W i).cap w := (z.1 i).property.2.2.2.2 w
  have ha (i : ι) : 0 ≤ amplitude z i := (hlo i).trans (z.2 i).property.1
  have hh (i : ι) : 0 ≤ hi i := (ha i).trans (z.2 i).property.2
  rw [jet_assembled]
  refine (norm_sum_le _ _).trans (le_trans ?_ (hs.sum_le_tsum s
    (fun i _ => mul_nonneg (hh i) ((norm_nonneg _).trans (hj i)))))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (ha i)]
  exact mul_le_mul (z.2 i).property.2 (hj i) (norm_nonneg _) (hh i)

/-- Smooth closure of all finite sums, including sums with independently
chosen profiles and amplitudes at each truncation. -/
def family (W : ι → Window) (lo hi : ι → ℝ) : Set Smooth :=
  closure (range (fun p : Finset ι × Trials W lo hi => assembled p.1 p.2))

theorem assembled_mem (s : Finset ι) (z : Trials W lo hi) :
    assembled s z ∈ family W lo hi := subset_closure ⟨(s,z), rfl⟩

theorem family_bound (hlo : 0 ≤ lo) (w : List Bool)
    (hs : Summable (fun i => hi i * (W i).cap w)) {g : Smooth} (hg : g ∈ family W lo hi) :
    ‖jet w g‖ ≤ ∑' i, hi i * (W i).cap w := by
  have hc : IsClosed {f : Smooth | ‖jet w f‖ ≤ ∑' i, hi i * (W i).cap w} :=
    isClosed_le (continuous_jet w).norm continuous_const
  refine closure_minimal ?_ hc hg
  rintro _ ⟨⟨s,z⟩, rfl⟩
  exact assembled_bound hlo w hs s z

theorem compact_family (hlo : 0 ≤ lo)
    (hs : ∀ w, Summable (fun i => hi i * (W i).cap w)) :
    IsCompact (family W lo hi) := by
  let : TopologicalSpace.PseudoMetrizableSpace Smooth :=
    observe_embedding.toIsInducing.pseudoMetrizableSpace
  apply isCompact_iff_isSeqCompact.mpr
  intro g hg
  have hb : SmoothLimit.BoundedJets g :=
    fun w => ⟨_, fun n => family_bound hlo w (hs w) (hg n)⟩
  obtain ⟨f, φ, hφ, ht⟩ := hb.subsequence
  exact ⟨f, isClosed_closure.mem_of_tendsto ht (Eventually.of_forall fun n => hg (φ n)),
    φ, hφ, ht⟩

/-- Conditional reduction. The last hypothesis is the unresolved step for
a cascade. The conclusion gives one smooth datum up to subtraction of its
mean and does not specify any one of the selected finite trials. -/
theorem from_unbounded_assignments {α S : ℝ}
    (hα : 1 < α) (hu : α ≤ 2) (hS : 0 < S)
    (hW : ∀ i, (W i).profiles.Nonempty) (hlo : 0 ≤ lo) (hI : lo ≤ hi)
    (hs : ∀ w, Summable (fun i => hi i * (W i).cap w))
    (stage : ∀ B : ℝ, ∃ s : Finset ι, ∃ F : C(live W lo hi α S s, Trials W lo hi),
      ∀ z, F z = z.val → ∃ t : Icc (0:ℝ) S,
        B < (wiener α ((paths hα hu S s z).1 t).val).toReal) :
    ∃ f ∈ family W lo hi, ∃ T ≤ S, BlowupAt α T (center f.val) := by
  by_contra h
  apply h
  apply Outer.compact_failure hα hu hS (compact_family hlo hs) (fun f _ => f.regular)
  · intro f _
    have ht := (continuous_sqDist 4 f).continuousWithinAt (s := family W lo hi) (x := f)
    change Tendsto _ _ (𝓝 (sqDist 4 f.val f.val)) at ht
    rw [← dist_sq_eq, dist_self, zero_pow (by decide : 2 ≠ 0)] at ht
    exact ht
  intro B
  obtain ⟨s, F, hF⟩ := stage B
  rcases selection hα hu hS hW hI F with ⟨z, T, hT, hb⟩ | ⟨z, hz⟩
  · exact False.elim (h ⟨_, assembled_mem s z, T, hT, hb⟩)
  obtain ⟨t, ht⟩ := hF z hz
  let d := datumOnLive s z
  have hd := SmoothStability.solves d
  have he : ((paths hα hu S s z).1 t).val = scalar d t := flow_eq hα hu d hd t
  rw [he] at ht
  exact ⟨_, assembled_mem s z.val, S, le_rfl, _, _, hd, t, t.property, ht⟩

end GsqgSingular.Schauder
