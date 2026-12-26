/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphPacket
public import GsqgSingular.EarlyEnergyUpgrade

@[expose] public section

/-!
# Higher order bounds for a fixed packet

At a larger threshold the solution at the new order agrees with the
previously selected physical path. Hence the slow hypotheses of the
early energy upgrade can be supplied at every fixed order.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000
open Set Filter
open scoped ENNReal ContDiff
namespace GsqgSingular.SlowGraph.Prepared
open Causal EarlyEnergy PV.Convolution

variable {ε B : ℝ} {m : ℕ}

theorem upgrade (a : Parameters) (P : Profile a.α ε m) (hB : 1 ≤ B) (hρ : P.ρ = taper)
    (i : ℕ) (D V : ℝ) (hD : P.levelBound (EarlyEnergy.order i+1+1) ≤ D) :
    ∀ᶠ l in atTop, ∀ {R a₀} (h : Prepared P a.C a.H B a.lo a.hi R a₀ l)
      {j} (d : FrameData (a.tune j) a.H a.lo a.hi l) (ht : 0 < d.T)
      {X : ℝ → PreparedOld.Input a.α B l} (hX : ContinuousOn X (Icc 0 d.T)) (θ : Path),
      (d.packet X θ (h.scalar d ht hX)).Slow ((a.adjust D V).tune i) l d.T := by
  let n := EarlyEnergy.order i+1+1
  let P' := P.atOrder (Nat.succ_pos n)
  filter_upwards [prepared P' (zero_lt_one.trans_le a.mass) (zero_le_one.trans a.strain)
    hB a.positive a.hi 0 (n+1)] with l h' R a₀ h j d ht X hX θ
  let e := d.reindex i D V
  have hw : h.scalar d ht hX = h'.scalar e ht hX :=
    h.same_scalar d ht hX h' rfl rfl
  rw [hw]
  exact h'.packet_slow e ht hX le_rfl le_rfl le_rfl
    (hD.trans (le_max_right _ _)) hρ θ

theorem upgrade_early (a : Parameters) (P : Profile a.α ε m) (hB : 1 ≤ B) (hρ : P.ρ = taper)
    (i : ℕ) (D V : ℝ) (hD : P.levelBound (EarlyEnergy.order i+1+1) ≤ D) :
    ∀ᶠ l in atTop, ∀ {R a₀} (h : Prepared P a.C a.H B a.lo a.hi R a₀ l)
      {j} (d : FrameData (a.tune j) a.H a.lo a.hi l) (ht : 0 < d.T)
      {X : ℝ → PreparedOld.Input a.α B l} (hX : ContinuousOn X (Icc 0 d.T)) (θ : Path),
      (d.packet X θ (h.scalar d ht hX)).Slow ((a.adjust D V).tune i) l d.S := by
  filter_upwards [upgrade a P hB hρ i D V hD] with l hg R a₀ h j d ht X hX θ
  exact (hg h d ht hX θ).restrict d.time.2

end GsqgSingular.SlowGraph.Prepared
