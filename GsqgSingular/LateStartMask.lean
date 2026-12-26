/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartClip
public import GsqgSingular.PreparedYoungPacket

@[expose] public section

/-!
# Cutoff powers at the output of each tuple
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open PreparedYoung.Packet

variable {P : Moving} {U : Set ℝ} {K Δ B b : ℝ} {G : Grid}
    {E : Set ℝ} [CompactSpace E] {m : ℕ}

theorem layer_sub (hK : 0 ≤ K) (Δ : ℝ) (j : ℕ) (u v : P.Paths G K E m) :
    layer (P.admissible hK) Δ j (u-v) =
      layer (P.admissible hK) Δ j u - layer (P.admissible hK) Δ j v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [layer_succ, ih, layer_succ, layer_succ]
    exact map_sub _ _ _

theorem slice_nonneg (U : Set ℝ) (u : P.Paths G K E m) : 0 ≤ P.sliceMass U u :=
  tsum_nonneg fun _ => (P.slice_bounds ..).1

namespace Clip
variable (c : Clip P U)

include c in
theorem slice_sum {ι : Type*} (s : Finset ι) (f : ι → P.Paths G K E m) :
    P.sliceMass U (∑ i ∈ s, f i) ≤ ∑ i ∈ s, P.sliceMass U (f i) := by
  simp only [← c.exact_norm, apply, map_sum]
  exact norm_sum_le _ _

include c in
theorem slice_sub (u v : P.Paths G K E m) :
    P.sliceMass U (u-v) ≤ P.sliceMass U u + P.sliceMass U v := by
  simp only [← c.exact_norm, apply, map_sub]
  exact norm_sub_le _ _

theorem admissible (hK : 0 ≤ K) : Admissible (c.weights P.W) K P.base :=
  ⟨hK, P.base_pos.le, fun _ => le_rfl, fun t => (P.radius_bounds (c.time t)).2⟩

theorem mask_commute (hK : 0 ≤ K) {C : ℤ → ℂ}
    (hs : Summable (PacketBudget.windowCost G m K P.base C)) (u : P.Paths G K E m) :
    c.apply ((P.admissible hK).mask G E m C u) =
      (c.admissible hK).mask G E m C (c.apply u) := by
  refine Capped.ext fun i => ContinuousMap.ext fun t => ?_
  rw [coeff_apply]
  have h := (ContinuousMap.evalCLM ℂ (c.time t)).hasSum
    ((P.admissible hK).mask_coeff hs u i)
  have h' := (ContinuousMap.evalCLM ℂ t).hasSum
    ((c.admissible hK).mask_coeff hs (c.apply u) i)
  refine h.unique (h'.congr_fun ?_)
  intro n
  change C n • coeff u (i-n) (c.time t) = C n • coeff (c.apply u) (i-n) t
  rw [coeff_apply]


theorem slice_layer_eq (hK : 0 ≤ K) (hb : CutBound G Δ 0 m K P.base B b)
    (j : ℕ) (u : P.Paths G K E m) :
    c.apply (layer (P.admissible hK) Δ j u) =
      layer (c.admissible hK) Δ j (c.apply u) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [layer_succ,layer_succ,← ih]
    exact c.mask_commute hK hb.summable _

include c in
theorem slice_layer (hK : 0 ≤ K) (hb : CutBound G Δ 0 m K P.base B b) (hB : 0 ≤ B)
    (j : ℕ) (u : P.Paths G K E m) :
    P.sliceMass U (layer (P.admissible hK) Δ j u) ≤
      (B * log 2)^j * P.sliceMass U u := by
  rw [← c.exact_norm,← c.exact_norm,c.slice_layer_eq hK hb]
  exact norm_layer _ hb hB j _

include c in
theorem slice_clock (β : C(P.Time,ℂ)) {M : ℝ} (hM : 0 ≤ M)
    (hβ : ∀ t : P.Time, (t:ℝ) ∈ U → ‖β t‖ ≤ M) (u : P.Paths G K E m) :
    P.sliceMass U ((clock G (ENNReal.ofReal K) P.W E m β).map u) ≤ M * P.sliceMass U u := by
  rw [← c.exact_norm,← c.exact_norm,c.clock_apply]
  refine ((clock G _ _ _ _ _).bound_apply _).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (ContinuousMap.norm_le _ hM).mpr fun t => hβ (c.time t) (c.inside t)

end Clip
end GsqgSingular.LateStart
