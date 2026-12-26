/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationResidual
public import GsqgSingular.LateIterationReflect
public import GsqgSingular.LateGraphLocalized
public import GsqgSingular.LateProfileSource
public import GsqgSingular.LateProfileSheet

@[expose] public section

/-!
# The projected error as an actual field

The discarded part is formed before multiplication by the spatial
window. The field estimate includes all frequencies created by this
multiplication, also those below the cap.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration.Scheme
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open LateProfile.Primitive (Localized edge total)
open LateProfile.Lattice (field_add field_mask field_sub realizes_field geometric_weight projected_total)
open scoped LateGraph.Moving

variable {P : Moving} {G : Grid} {K Δ B c ε : ℝ} {hK : 0 ≤ K}
    {m n : ℕ} (S : Scheme P G (domain ε) m hK Δ) (r : Row P G K (domain ε) m)
    (he : 0 < ε) (hu : ε ≤ 1/10) (hΔ : 0 < Δ)
    (hr : S.residual r = r.f)
    (hb : ∀ i < n, CutBound G Δ (i+1) m K P.base B c)
    (hp : ∀ i < n, (S.run r i).Reflects)
    (hs : ∀ i < n, ∀ t, Localized (G.period/2) (edge Δ i)
      (Capped.field (S.run r i).f t) ε)

include he hu hΔ hr hb hp hs

theorem projected_sum :
    S.residual (S.run r n) = (S.run r n).f +
      ∑ i ∈ Finset.range n, window hK Δ (i+1) ((S.run r i).f - low (S.run r i).f) := by
  rw [S.residual_sum hb r hr]
  refine congrArg ((S.run r n).f + ·) (Finset.sum_congr rfl fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  exact missed_of_support _ ((P.admissible hK).mask_of_localized he hu hΔ (hb i hi')
    (hp i hi').2.2.2.1 (hs i hi'))

theorem projected_field (t : P.Time) :
    Capped.field (S.residual (S.run r n)) t =
      total n (eta G Δ) (fun i => Capped.field (S.run r i).f t)
        (fun i => Capped.field (low (S.run r i).f) t) := by
  let L : P.Paths G K (domain ε) m →+ Field :=
    AddMonoidHom.mk' (fun u => Capped.field u t)
      (fun u v => funext fun z => field_add u v t z.1 z.2)
  change L (S.residual (S.run r n)) = _
  rw [S.projected_sum r he hu hΔ hr hb hp hs,map_add,map_sum,total]
  refine congrArg (L (S.run r n).f + ·) (Finset.sum_congr rfl fun i hi => ?_)
  funext z
  exact (field_mask hK (hb i (Finset.mem_range.mp hi)) _ t z.1 z.2).trans
    (congrArg ((eta G Δ (i+1) z.1) * ·)
      (field_sub (S.run r i).f (low (S.run r i).f) t z.1 z.2))

omit he hu hΔ hr hb hp hs

/-- The estimate has no factor depending on the number of rows.
The support control is used only to recover the physical sum from the
stored source. The smallness comes from the ordinary spatial norm. -/
theorem final_error {M A C a : ℝ} {hM₂ : 0 ≤ M^2}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : Scheme P G (domain ε) m hM₂ Δ) (r : Row P G (M^2) (domain ε) m)
    (O : Observation (domain ε) m H)
    (he : 0 < ε) (hu : ε ≤ 1/10) (hΔ : 0 < Δ)
    (hr : S.residual r = r.f)
    (hb : ∀ i < n, CutBound G Δ (i+1) m (M^2) P.base B c)
    (hp : ∀ i < n, (S.run r i).Reflects)
    (hs : ∀ i < n, ∀ t, Localized (G.period/2) (edge Δ i)
      (Capped.field (S.run r i).f t) ε)
    (hm : 1 ≤ M) (hn : n = PacketBudget.rounds M) (hρ : 122000 ≤ P.base*M)
    (h₀ : P.r₀ ≤ 1) (ha : a ≤ 1)
    (hA : 0 ≤ A) (hc : 2^m * P.workCost m ≤ A)
    (hC : 1 ≤ C) (hcost : 2^m*C*A ≤ Real.exp (500*M))
    (hy : ∀ i ≤ n, P.Y O (S.run r i).f ≤ (1/2:ℝ)^i * a)
    (hη : ∀ i < n, GraphLevel.Estimates.Bounded (GraphLevel.Estimates.domain ε) m C
      (fun z => eta G Δ (i+1) z.1)) (t : P.Time) :
    GraphLevel.Estimates.Bounded (GraphLevel.Estimates.domain ε) m
      (Real.exp (-60000*M)) (Capped.field (S.residual (S.run r n)) t) := by
  rw [S.projected_field r he hu hΔ hr hb hp hs]
  exact projected_total (W := P.W) (t := t) (U := fun i => (S.run r i).f)
    (η := eta G Δ) he hu rfl hm hn hρ (P.radius_bounds t).1 hA hC hcost
    (fun i hi => geometric_weight t h₀ hc (hy i hi) ha)
    (fun i _ => realizes_field _ _) (fun i _ => realizes_field _ _) hη

end GsqgSingular.LateIteration.Scheme
