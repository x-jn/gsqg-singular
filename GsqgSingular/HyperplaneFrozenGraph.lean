module

public import GsqgSingular.HyperplaneHamiltonian
public import GsqgSingular.HyperplaneFullHigh

@[expose] public section

/-!
# The complex graph version of the frozen right inverse

The two real components of the data are separated by parity first
and by real and imaginary parts second. The star norm acts on parity.
The change of coordinates commutes with both Bochner integrals of
the frozen inverse.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set Filter GsqgSingular.Propagator
open Band (Scales Profile Space)

variable {a t r κ : ℝ} {E : Type*} [NormedAddCommGroup E]

/-- In each parity sector, stack the real and imaginary parts before
computing its L² norm. -/
def doubleStar (κ : ℝ) (X : Pair (Pair E)) :=
  (1 + κ⁻¹) * ‖(WithLp.toLp 2 (X.fst.fst,X.snd.fst) : Pair E)‖ +
    ‖(WithLp.toLp 2 (X.fst.snd,X.snd.snd) : Pair E)‖

theorem doubleStar_parts (hk : 0 < κ) (X : Pair (Pair E)) :
    star κ X.fst ≤ doubleStar κ X ∧ star κ X.snd ≤ doubleStar κ X ∧
      doubleStar κ X ≤ star κ X.fst + star κ X.snd := by
  let A : Pair E := WithLp.toLp 2 (X.fst.fst,X.snd.fst)
  let B : Pair E := WithLp.toLp 2 (X.fst.snd,X.snd.snd)
  have hu : 0 ≤ 1 + κ⁻¹ := by positivity
  refine ⟨add_le_add (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ A) hu)
    (WithLp.norm_fst_le _ B),add_le_add
    (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ A) hu) (WithLp.norm_snd_le _ B),?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left (pair_le_sum A) hu) (pair_le_sum B)).trans_eq ?_
  rw [mul_add,add_add_add_comm]
  rfl

section Transfer
variable [NormedSpace ℝ E] [CompleteSpace E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem transfer_frozen {A : ℝ → E →L[ℝ] E} {B : ℝ → V →L[ℝ] V}
    (hA : ContinuousOn A (Icc a t)) (hB : ContinuousOn B (Icc a t))
    (P : E →L[ℝ] E) (Q : V →L[ℝ] V)
    (ι : E →L[ℝ] V) (hc : ∀ v ∈ Icc a t, ∀ x, ι (A v x) = B v (ι x))
    (hp : ∀ x, ι (P x) = Q (ι x)) {F : ℝ → E} (hF : IntervalIntegrable F volume a t)
    (hr : r ∈ Icc a t) :
    ι (frozen hA P hF r) = frozen hB Q (integrable_map_time ι hF) r := by
  have hf := map_integrable P hF
  have hu : IntervalIntegrable (fun u => flow hA u r (F u - P (F u))) volume a r :=
    (duhamel_integrable hA hr (hF.sub hf)).mono_set
      (uIcc_subset_uIcc_left (Icc_subset_uIcc hr))
  have hv := (duhamel_integrable hA hr hf).mono_set
    (uIcc_subset_uIcc (Icc_subset_uIcc hr) right_mem_uIcc)
  rw [frozen_eq hA P hF hr,frozen_eq hB Q _ hr,map_sub,
    ← ι.intervalIntegral_comp_comm hu,← ι.intervalIntegral_comp_comm hv]
  congr 1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr.1]
    intro u hu
    change ι (flow hA u r (F u - P (F u))) = flow hB u r (ι (F u) - Q (ι (F u)))
    rw [← transfer_flow hA hB ι hc (Icc_subset_Icc_right hr.2 hu) hr,map_sub,hp]
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr.2]
    intro u hu
    change ι (flow hA u r (P (F u))) = flow hB u r (Q (ι (F u)))
    rw [← transfer_flow hA hB ι hc (Icc_subset_Icc_left hr.1 hu) hr,hp]

end Transfer

variable {ν : Measure ℝ} {q R ε : ℝ}

def graphStar (s : Scales q R ε) (p : Profile ε ν) (κ : ℝ) (f : FullGraph ν) :=
  doubleStar κ ((graphEquiv s p).symm f)

theorem graphProjection_pull (s : Scales q R ε) (p : Profile ε ν)
    (P : Graph ν →L[ℝ] Graph ν) (f : FullGraph ν) :
    (graphEquiv s p).symm (graphProjection s p P f) = block P P ((graphEquiv s p).symm f) := by
  obtain ⟨X,rfl⟩ := (graphEquiv s p).surjective f
  rw [graphProjection_apply,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]

theorem pull_commute (s : Scales q R ε) (p : Profile ε ν)
    (U : Pair (Graph ν) →L[ℝ] Graph ν)
    (hU : ∀ P : Graph ν →L[ℝ] Graph ν, ∀ X, U (block P P X) = P (U X))
    (P : Graph ν →L[ℝ] Graph ν) (f : FullGraph ν) :
    (U.comp (graphEquiv s p).symm.toContinuousLinearMap) (graphProjection s p P f) =
      P ((U.comp (graphEquiv s p).symm.toContinuousLinearMap) f) := by
  change U ((graphEquiv s p).symm (graphProjection s p P f)) =
    P (U ((graphEquiv s p).symm f))
  rw [graphProjection_pull,hU]

def GraphFrozenEstimate (s : Scales q R ε) (p : Profile ε ν)
    {B : ℝ → FullGraph ν →L[ℝ] FullGraph ν} (hB : ContinuousOn B (Icc a t))
    (Q : FullGraph ν →L[ℝ] FullGraph ν) (κ : ℝ) (ρ : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ N, 0 ≤ N → ∀ F : ℝ → FullGraph ν, ∀ hF : IntervalIntegrable F volume a t,
    (∀ᵐ u, u ∈ Icc a t → graphStar s p κ (F u) ≤ N * ρ u) →
    ∀ u ∈ Icc a t, ‖(graphEquiv s p).symm (frozen hB Q hF u)‖ ≤ C * N * ρ u

theorem FrozenEstimate.graph (s : Scales q R ε) (p : Profile ε ν)
    {A : ℝ → Graph ν →L[ℝ] Graph ν} {P : Graph ν →L[ℝ] Graph ν}
    {ρ : ℝ → ℝ} {C : ℝ} {hA : ContinuousOn A (Icc a t)}
    (h : FrozenEstimate hA P κ ρ C) (hk : 0 < κ)
    (hB : ContinuousOn (fun u => graphProjection s p (A u)) (Icc a t)) :
    GraphFrozenEstimate s p hB (graphProjection s p P) κ ρ (2*C) := by
  intro N hn F hF hb u hu
  let Q := graphProjection s p P
  let X := (graphEquiv s p).symm (frozen hB Q hF u)
  have hp (U : Pair (Graph ν) →L[ℝ] Graph ν)
      (hU : ∀ T : Graph ν →L[ℝ] Graph ν, ∀ x, U (block T T x) = T (U x))
      (hV : ∀ x, star κ (U x) ≤ doubleStar κ x) :
      ‖U X‖ ≤ C * N * ρ u := by
    let ι := U.comp (graphEquiv s p).symm.toContinuousLinearMap
    have he := transfer_frozen hB hA Q P ι (fun v _ => pull_commute s p U hU (A v))
      (pull_commute s p U hU P) hF hu
    have hs : StarSource κ ρ a t N (fun r => ι (F r)) := by
      refine ⟨integrable_map_time ι hF,?_⟩
      filter_upwards [hb] with r hr hr'
      exact (hV ((graphEquiv s p).symm (F r))).trans (hr hr')
    change ‖ι (frozen hB Q hF u)‖ ≤ _
    rw [he]
    exact h N hn _ hs u hu
  have h₁ := hp copy₁ (fun _ _ => rfl) (fun x => (doubleStar_parts hk x).1)
  have h₂ := hp copy₂ (fun _ _ => rfl) (fun x => (doubleStar_parts hk x).2.1)
  exact ((pair_le_sum X).trans (add_le_add h₁ h₂)).trans_eq (by ring)

theorem constant_graph_flow (s : Scales q R ε) (p : Profile ε ν)
    {A : Graph ν →L[ℝ] Graph ν} (hA : ContinuousOn (fun _ => A) (Icc a t))
    (hB : ContinuousOn (fun _ => graphProjection s p A) (Icc a t))
    (hr : r ∈ Icc a t) {u : ℝ} (hu : u ∈ Icc a t) :
    flow hB r u = graphProjection s p (flow hA r u) := by
  apply ContinuousLinearMap.ext
  intro f
  apply (graphEquiv s p).symm.injective
  rw [graphProjection_pull]
  have hp (U : Pair (Graph ν) →L[ℝ] Graph ν)
      (hU : ∀ T : Graph ν →L[ℝ] Graph ν, ∀ x, U (block T T x) = T (U x)) :
      U ((graphEquiv s p).symm (flow hB r u f)) =
        U (block (flow hA r u) (flow hA r u) ((graphEquiv s p).symm f)) := by
    rw [hU]
    exact (transfer_flow hB hA (U.comp (graphEquiv s p).symm.toContinuousLinearMap)
      (fun _ _ => pull_commute s p U hU A) hr hu f).symm
  exact congrArg (WithLp.toLp 2) (show ((graphEquiv s p).symm (flow hB r u f)).ofLp =
    (block (flow hA r u) (flow hA r u) ((graphEquiv s p).symm f)).ofLp from
    Prod.ext (hp copy₁ (fun _ _ => rfl)) (hp copy₂ (fun _ _ => rfl)))

end GsqgSingular.Hyperplane
