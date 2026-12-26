/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphData
public import GsqgSingular.SlowGraphStream
public import GsqgSingular.EarlyEnergyPrepared

@[expose] public section

/-!
# Full and restricted packet inputs

The unmasked old stream forcing the graph and the masked old velocity
in the physical packet coincide on both active bands.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000
open Set Filter
open scoped ENNReal ContDiff
namespace GsqgSingular.SlowGraph.Prepared
open Causal EarlyEnergy PV.Convolution

variable {ε H l B R lo hi : ℝ} {m a : ℕ}
    {p : Tuning} {P : Profile p.α ε m}
    (h : Prepared P p.C H B lo hi R a l) (d : FrameData p H lo hi l)
    (ht : 0 < d.T) {X : ℝ → PreparedOld.Input p.α B l} (hX : ContinuousOn X (Icc 0 d.T))

theorem agrees :
    (frame d ht h.frequency).Agrees p.C (path hX) (Old.field p H X d.lam) :=
  fun t z hy hy' => PreparedOld.localized_core p.C H (d.lam t) (X t) z hy hy'

variable (hn : p.m+1+1+1 ≤ m) (ha : m ≤ a) (hR : 0 ≤ R)
    (hD : P.levelBound (p.m+1+1) ≤ p.D) (hρ : P.ρ = taper)

include hn ha hR hD hρ

theorem packet_slow (θ : Path) :
    (d.packet X θ (h.scalar d ht hX)).Slow p l d.T :=
  h.stream_slow (frame d ht h.frequency) d.frequency.1 d.frequency.2 (path hX)
    hn ha hR hD hρ (h.agrees d ht hX) (Young.field p l θ)

theorem early_slow (θ : Path) :
    (d.packet X θ (h.scalar d ht hX)).Slow p l d.S :=
  (h.packet_slow d ht hX hn ha hR hD hρ θ).restrict d.time.2


theorem packet_track (θ : Path)
    (hOld : EarlyProfile.Spatial d.T (p.m+1) (Old.field p H X d.lam)) :
    let s := d.packet X θ (h.scalar d ht hX)
    BareGlue.Track d.T (p.m+1) s.Wb (s.slowTime p l) :=
  (h.packet_slow d ht hX hn ha hR hD hρ θ).track_order le_rfl
    (frame d ht h.frequency).continuous_chi (frame d ht h.frequency).shear_continuous
    ((frame d ht h.frequency).speed_continuous p.α) hOld

theorem packet_time (θ : Path)
    (hOld : EarlyProfile.Spatial d.T (p.m+1) (Old.field p H X d.lam)) :
    BareGlue.Track d.T 6 (h.scalar d ht hX) (UniformDecay.time d.T (h.scalar d ht hX)) :=
  ((h.packet_track d ht hX hn ha hR hD hρ θ hOld).lower
      (p.order.trans (Nat.le_succ _))).with_time ht

omit hn ha hR hD hρ in
/-- Keep the graph selected at any positive order, even if that order
is lower than the order requested by the packet estimates. -/
theorem uniform_slow (p : Tuning) (P : Profile p.α ε m)
    (hH : 0 ≤ H) (hB : 1 ≤ B) (hlo : 0 < lo) (hi : ℝ)
    (hD : P.levelBound (p.m+1+1) ≤ p.D) (hρ : P.ρ = taper) :
    ∀ᶠ l in atTop, ∀ {R a} (h : Prepared P p.C H B lo hi R a l)
      (d : FrameData p H lo hi l) (ht : 0 < d.T) {X : ℝ → PreparedOld.Input p.α B l}
      (hX : ContinuousOn X (Icc 0 d.T)) (θ : Path),
      (d.packet X θ (h.scalar d ht hX)).Slow p l d.T := by
  let n := p.m+1+1
  filter_upwards [prepared (P.atOrder (Nat.succ_pos n)) (zero_lt_one.trans_le p.mass)
    hH hB hlo hi 0 (n+1)] with l h' R a h d ht X hX θ
  rw [h.same_scalar d ht hX h' rfl rfl]
  exact h'.packet_slow d ht hX le_rfl le_rfl le_rfl hD hρ θ

end GsqgSingular.SlowGraph.Prepared
