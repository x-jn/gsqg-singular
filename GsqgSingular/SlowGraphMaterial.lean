/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphPacket
public import GsqgSingular.EarlyEnergyMeasured

@[expose] public section

/-!
# Full temporal and material control in the physical frame
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000
open Set Filter
open scoped ENNReal ContDiff
namespace GsqgSingular.SlowGraph.Prepared
open Causal EarlyEnergy PV.Convolution StripTimes

variable {ε H l B R lo hi t : ℝ} {m a i : ℕ}
    {p : Tuning} {P : Profile p.α ε m}
    (h : Prepared P p.C H B lo hi R a l) (d : FrameData p H lo hi l)
    (ht : 0 < d.T) {X : ℝ → PreparedOld.Input p.α B l} (hX : ContinuousOn X (Icc 0 d.T))

variable (hn : p.m+1+1+1 ≤ m) (ha : m ≤ a) (hR : 0 ≤ R)
    (hD : P.levelBound (p.m+1+1) ≤ p.D) (hρ : P.ρ = taper)

include h ht hX in
theorem old_spatial (n : ℕ) : EarlyProfile.Spatial d.T n (Old.field p H X d.lam) := by
  have hl := zero_lt_one.trans_le h.large
  have hp := h.frequency
  exact Old.spatial P.lower h.constant h.largeR hX d.lam_cont_full H h.scales.pos
    (show 0 < lo/l^2 by positivity)
    (fun t h' => (frame d ht h.frequency).frequency_lower h.large d.frequency.1 ⟨t,h'⟩) n

include hn ha hR hD hρ


theorem track :
    BareGlue.Track d.T 6 (h.scalar d ht hX) (UniformDecay.time d.T (h.scalar d ht hX)) :=
  h.packet_time d ht hX hn ha hR hD hρ 0 (h.old_spatial d ht hX (p.m+1))

theorem material {θ : Path} (hw : d.Whole X θ) {V : Velocity}
    (hi : 6 ≤ i) (ht' : t ∈ Icc 0 d.T)
    (hv : ContDiff ℝ ∞ (V t)) (hc : d.Close X V i t) :
    let s := d.packet X θ (h.scalar d ht hX)
    BareGlue.accurate p.α (p.d l) (s.ν t) (width p.α l) (p.M l)
      (s.wind V t) (h.scalar d ht hX t) (UniformDecay.time d.T (h.scalar d ht hX) t) :=
  hw.background (h.packet_slow d ht hX hn ha hR hD hρ θ)
    (h.track d ht hX hn ha hR hD hρ) ht hi ht' hv hc

omit hn ha hR hD hρ in
theorem uniform_track (p : Tuning) (P : Profile p.α ε m)
    (hH : 0 ≤ H) (hB : 1 ≤ B) (hlo : 0 < lo) (hi : ℝ)
    (hD : P.levelBound (p.m+1+1) ≤ p.D) (hρ : P.ρ = taper) :
    ∀ᶠ l in atTop, ∀ {R a} (h : Prepared P p.C H B lo hi R a l)
      (d : FrameData p H lo hi l) (ht : 0 < d.T) {X : ℝ → PreparedOld.Input p.α B l}
      (hX : ContinuousOn X (Icc 0 d.T)),
      BareGlue.Track d.T 6 (h.scalar d ht hX) (UniformDecay.time d.T (h.scalar d ht hX)) := by
  let n := p.m+1+1
  filter_upwards [prepared (P.atOrder (Nat.succ_pos n)) (zero_lt_one.trans_le p.mass)
    hH hB hlo hi 0 (n+1)] with l h' R a h d ht X hX
  rw [h.same_scalar d ht hX h' rfl rfl]
  exact h'.track d ht hX le_rfl le_rfl le_rfl hD hρ

end GsqgSingular.SlowGraph.Prepared
