/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalEnvelope
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Pointwise repair by a Hilbert projection

A compact family may carry a stronger topology than the ambient space in
which the distances are measured. An injective continuous realization in
a real inner product space with convex image suffices. Compactness here
is a hypothesis on the admissible family, independent of the time path.
-/

noncomputable section

open Set
namespace GsqgSingular.Causal

section Nearest

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [TopologicalSpace V]

private theorem nearest_dist {x y p q : H}
    (hx : inner ℝ (x - p) (q - p) ≤ 0) (hy : inner ℝ (y - q) (p - q) ≤ 0) :
    dist p q ≤ dist x y := by
  rw [dist_eq_norm_sub, dist_eq_norm_sub]
  rcases (norm_nonneg (p - q)).eq_or_lt with hz | hp
  · rw [← hz]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ hp
  refine le_trans ?_ (real_inner_le_norm (x - y) (p - q))
  rw [← sq, ← real_inner_self_eq_norm_sq]
  rw [← neg_sub p q, inner_neg_right] at hx
  simp only [inner_sub_left] at hx hy ⊢
  linarith only [hx, hy]

/-- Nearest points vary continuously even in the compact family's original
topology. After realization the selector is nonexpansive. -/
theorem compact_projection [CompactSpace V] [Nonempty V]
    {e : V → H} (he : Continuous e) (hi : Function.Injective e) (hc : Convex ℝ (range e)) :
    ∃ P : C(H, V), LipschitzWith 1 (e ∘ P) ∧ (∀ v, P (e v) = v) ∧
      (∀ x v, ‖x - e (P x)‖ ≤ ‖x - e v‖) ∧
      (∀ x v, ‖x - e v‖ ≤ ‖x - e (P x)‖ → P x = v) := by
  have hex (x : H) : ∃ v : V, ‖x - e v‖ = ⨅ w : range e, ‖x - w.val‖ := by
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := exists_norm_eq_iInf_of_complete_convex
      (range_nonempty e) (isCompact_range he).isComplete hc x
    exact ⟨v, hv⟩
  choose p hp using hex
  have hmin (x : H) (v : V) : ‖x - e (p x)‖ ≤ ‖x - e v‖ := by
    rw [hp]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩
      (⟨e v, mem_range_self v⟩ : range e)
  have hv (x : H) (v : V) : inner ℝ (x - e (p x)) (e v - e (p x)) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hc (mem_range_self (p x))).mp (hp x)
      _ (mem_range_self v)
  have hne : LipschitzWith 1 (e ∘ p) :=
    LipschitzWith.mk_one fun x y => nearest_dist (hv x (p y)) (hv y (p x))
  have hcont : Continuous p :=
    (he.isClosedEmbedding hi).toIsEmbedding.continuous_iff.mpr hne.continuous
  have hu (x : H) (v : V) (h : ‖x - e v‖ ≤ ‖x - e (p x)‖) : p x = v := by
    have hw := (norm_eq_iInf_iff_real_inner_le_zero hc (mem_range_self v)).mp
      ((le_antisymm h (hmin x v)).trans (hp x)) _ (mem_range_self (p x))
    apply hi
    exact dist_le_zero.mp ((nearest_dist (hv x v) hw).trans_eq (dist_self x))
  refine ⟨⟨p, hcont⟩, hne, ?_, hmin, hu⟩
  intro v
  exact hu (e v) v (by rw [sub_self, norm_zero]; exact norm_nonneg _)

end Nearest

variable {H V : Type*} [MetricSpace H] [TopologicalSpace V]

/-- Apply a continuous selector at the current time only. -/
def pointwise {T : ℝ} (P : C(H, V)) (F : C(Time T, H)) : C(Time T, V) :=
  P.comp F

theorem pointwise_stable {T : ℝ} {e : V → H} (he : Continuous e) {P : C(H, V)}
    (hp : LipschitzWith 1 (e ∘ P)) :
    PrefixStable (fun F : C(Time T, H) => (⟨e, he⟩ : C(V, H)).comp (pointwise P F)) := by
  intro t d f g h
  have h' := hp.dist_le_mul (f t) (g t)
  rw [NNReal.coe_one, one_mul] at h'
  exact h'.trans (h t le_rfl)

theorem pointwise_fixed {T : ℝ} {e : V → H} {P : C(H, V)}
    (hp : ∀ v, P (e v) = v) {F : C(Time T, H)} {b : Time T}
    (h : ∀ t ≤ b, F t ∈ range e) :
    EqOn (e ∘ pointwise P F) F (Iic b) := by
  intro t ht
  change e (P (F t)) = F t
  obtain ⟨v, hv⟩ := h t ht
  rw [← hv, hp v]

end GsqgSingular.Causal
