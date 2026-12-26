module

public import GsqgSingular.PropagatorSourceActual
public import GsqgSingular.PropagatorSourceMetric

@[expose] public section

/-! # The physical potential norm and ev:discard on the full lattice -/

noncomputable section
namespace GsqgSingular.Propagator

open Set Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving observation)

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

variable {ε α R K L Q S f h s D : ℝ} {φ : ℝ → ℝ}
    {b c M : ℕ} {G : Grid}
    (w : StripProfile α ε φ) (σ : Band.Scales (α-1) R ε)
    (H : DiscardScale L 1 f Q S h s D)
    (hK : 0 ≤ K) (u : (H.physical α b c).Paths G K (domain ε) M)

include hK in
theorem physical_price_mem :
    (H.physical α b c).Y (observation w σ M) u ∈
      sourcePrices w K L 1 f Q S h D b c G (coeff u) := by
  let A := H.physical α b c
  let O := observation w σ M
  exact ⟨fun j => A.A0 O K (G.freq j) (coeff u j),
    fun j => A.sourceEarly K (G.freq j) (coeff u j),fun j => A.Aj K (G.freq j) (coeff u j),
    fun _ => physical_control w σ H hK b c _ _,A.Y_summable O u,rfl⟩

include hK in
theorem physical_price (hs : s < -S) :
    (H.physical α b c).Y (observation w σ M) u =
      sourceNorm w K L 1 f Q S h D b c G (coeff u) := by
  let A := H.physical α b c
  let O := observation w σ M
  have hx := physical_price_mem (b := b) (c := c) w σ H hK u
  refine le_antisymm ?_ (sourceNorm_le H hx)
  unfold sourceNorm
  refine le_csInf ⟨_,hx⟩ ?_
  rintro _ ⟨a,i,J,hN,hsum,rfl⟩
  exact (A.Y_summable O u).tsum_le_tsum (fun j =>
    price_mono A.Lpos zero_le_one A.Dpos.le
      (physical_control_least w σ H hK hs (hN j)) (G.freq j)) hsum

include hK in
theorem physical_discard :
    Summable (tailMass G K (coeff u)) ∧
    (∑' j, tailMass G K (coeff u) j) ≤
      Q^(discardPower α M b c) * Real.exp (-(baseRadius f 1 / 2 * K)) *
        (H.physical α b c).Y (observation w σ M) u := by
  have hx := physical_price_mem (b := b) (c := c) w σ H hK u
  obtain ⟨hu,hb⟩ := ev_discard (w := w) (b := b) (c := c) (G := G)
    (F := coeff u) H hK ⟨_,hx⟩
  refine ⟨hu,hb.trans (mul_le_mul_of_nonneg_left (sourceNorm_le H hx) ?_)⟩
  have hQ := zero_lt_one.trans_le (one_le_two.trans H.scale)
  positivity

end GsqgSingular.Propagator
