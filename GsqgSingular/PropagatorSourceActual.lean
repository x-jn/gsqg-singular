module

public import GsqgSingular.PropagatorMovingSpace
public import GsqgSingular.PropagatorSourcePoint
public import GsqgSingular.LateGraphCompare

@[expose] public section

/-! # Identification of the three physical source controls

The analytic cap is allowed to lie below the frequency, as required
for the unprojected potential. No truncation is applied to the
polynomial factors.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving observation)
open WeightedStep (Course extend extend_on)

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

variable {ε α R K L Q S f h s D k g i : ℝ} {φ : ℝ → ℝ}
    {b c M : ℕ} {J : ℕ → ℝ} {N : Course ε M s}

def DiscardScale.physical (H : DiscardScale L 1 f Q S h s D) (α : ℝ) (b c : ℕ) : Moving :=
  { H.output α b c with f := f, fpos := H.frequency }

variable (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε)
    (H : DiscardScale L 1 f Q S h s D)

theorem physical_control (hK : 0 ≤ K) (b c : ℕ) (k : ℝ) (N : Course ε M s) :
    let A := H.physical α b c
    let O := observation w σ M
    CappedSource w K L 1 f Q S h b c k (A.A0 O K k N) (A.sourceEarly K k N) (A.Aj K k N) N := by
  intro A O
  refine ⟨⟨A.A0_nonneg ..,A.early_nonneg ..,fun _ _ => A.Aj_nonneg ..⟩,?_,?_,?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    have ht' : t ∈ Icc s (0:ℝ) := ⟨ht.1,ht.2.trans (neg_nonpos.mpr H.duration.le)⟩
    have hv := (A.early_le_iff K k N (A.early_nonneg K k N)).mp le_rfl ⟨t,ht'⟩ ht
    rw [height_finite hK] at hv
    rw [← total_jet_eq,extend_on N ht']
    exact hv
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    have ht' : t ∈ Icc s (0:ℝ) := ⟨H.start.2.trans ht.1,ht.2⟩
    have hv := (A.A0_le_iff O K k N (A.A0_nonneg O K k N)).mp le_rfl ⟨t,ht'⟩ ht
    rw [Moving.num,height_finite hK] at hv
    rw [extend_on N ht']
    exact hv
  intro j _
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
  have ht' : t ∈ Icc s (0:ℝ) := ⟨H.start.2.trans ht.1,ht.2⟩
  have hv := (A.Aj_le_iff K k N j (A.Aj_nonneg K k N j)).mp le_rfl ⟨t,ht'⟩ ht
  rw [Moving.num,height_finite hK] at hv
  rw [jetNorm,extend_on N ht']
  exact hv

theorem physical_control_least (hK : 0 ≤ K) (hs : s < -S)
    (hN : CappedSource w K L 1 f Q S h b c k g i J N) :
    let A := H.physical α b c
    let O := observation w σ M
    A.A0 O K k N ≤ g ∧ A.sourceEarly K k N ≤ i ∧ ∀ j ≤ M, A.Aj K k N j ≤ J j := by
  intro A O
  refine ⟨(A.A0_le_iff O K k N hN.1.1).mpr ?_,
    (A.early_le_iff K k N hN.1.2.1).mpr ?_,fun j hj =>
      (A.Aj_le_iff K k N j (hN.1.2.2 j hj)).mpr ?_⟩
  · intro t ht
    have hv := hN.energy_all H.start.2 H.duration t ht
    have hm : (t:ℝ) ∈ Icc s 0 := t.property
    rw [extend_on N hm] at hv
    rw [Moving.num,height_finite hK]
    exact hv
  · intro t ht
    have hv := hN.early_all hs H.duration t ht
    have hm : (t:ℝ) ∈ Icc s 0 := t.property
    rw [extend_on N hm] at hv
    rw [height_finite hK]
    exact hv
  intro t ht
  have hv := hN.jet_all H.start.2 H.duration hj t ht
  have hm : (t:ℝ) ∈ Icc s 0 := t.property
  rw [jetNorm,extend_on N hm] at hv
  rw [Moving.num,height_finite hK]
  exact hv

end GsqgSingular.Propagator
