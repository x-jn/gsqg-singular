/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileThreshold
public import GsqgSingular.SlowGraphUpgrade
public import GsqgSingular.SlowGraphFamily
public import GsqgSingular.EarlyEnergyMeasured

@[expose] public section

/-!
# Slow values on the entire physical interval and every admitted order

The proof uses one graph on the whole interval. Reconstructing a
higher derivative does not change its scalar or exterior input.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open EarlyEnergy (Parameters FrameData Family Cb)
open SlowGraph (Profile Prepared prepared continuous_slice close_small)
open PV.Convolution (taper)
open UniformDecay (time)
open BareGlue (Track)
open OldField (strip)
open StripTimes (epsilon)

variable {e C₀ R : ℝ} {N j : ℕ} {D : ℕ → ℝ}

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000 in
theorem slow_profiles (a : Parameters) (P : Profile a.α e N) (V r : ℕ → ℝ)
    (hρ : P.ρ = taper) (hn : 14 ≤ N) (hR : 1 ≤ R) (hj : N ≤ j)
    (hC₀ : 1 ≤ C₀) (hD : P.levelBound 13 ≤ a.D)
    (hD' : ∀ k, P.levelBound (EarlyEnergy.order k+1+1) ≤ D k) :
    ∃ w : ℕ → ℝ, Monotone w ∧ (∀ k, r k ≤ w k) ∧
    ∀ᶠ l : ℝ in atTop,
      Prepared P a.C a.H C₀ a.lo a.hi R j l ∧
      ∀ (h : Prepared P a.C a.H C₀ a.lo a.hi R j l)
        {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
        {T L : ℝ} (Z : Family (a.tune 8) a.H a.lo a.hi l T L X) (ht : 0 < T)
        {O : X → ℝ → PreparedOld.Input a.α C₀ l}
        (hO : Continuous fun z : X × Icc 0 T => O z.1 z.2) (θ : X → Path),
        let Wb := h.family Z ht hO
        (∀ x, (Z.frame x).Whole (O x) (θ x)) →
        Z.Normalized Wb ∧
        ∀ x, let s := (Z.frame x).packet (O x) (θ x) (Wb x)
             Wb x 0 = strip P.φ ∧
             (∀ t ∈ Icc 0 T, Cb 40 (Wb x t) (P.levelBound 40)) ∧
             (∀ t ∈ Icc 0 (Z.S x), ∀ z, |Wb x t z - strip P.φ z| ≤ epsilon l^2) ∧
             s.Slow (a.tune 8) l T ∧
             Track T 6 (Wb x) (time T (Wb x)) ∧
             ∀ k, w k ≤ l → s.Slow ((a.adjust (D k) (V k)).tune k) l (Z.S x) := by
  have hH := zero_le_one.trans a.strain
  have hA := zero_lt_one.trans_le a.mass
  have hb := zero_le_one.trans hR
  have h₀ (k : ℕ) := SlowGraph.Prepared.upgrade_early a P hC₀ hρ k (D k) (V k) (hD' k)
  obtain ⟨w,hm,hr,hw⟩ := threshold h₀ r
  refine ⟨w,hm,hr,?_⟩
  let K := (SlowGraph.Clock.profile_estimate P.bump P.positive P.small 0).choose
  filter_upwards [prepared P hA hH hC₀ a.positive a.hi R j,
    SlowGraph.Prepared.uniform_bound (a.tune 8) P 40 hH hC₀ a.positive a.hi,
    close_small K N] with l hp hc hs
  refine ⟨hp,?_⟩
  intro h X _ _ T L Z ht O hO θ Wb hwhole
  refine ⟨h.family_normalized Z ht hO hR hj,?_⟩
  intro x s
  have hX := continuous_slice (p := a.tune 8) (X := O) hO x
  let d := Z.frame x
  have ho := (hwhole x).old.physical.old
  refine ⟨h.scalar_initial d ht hX,hc h d ht hX,?_,
    h.packet_slow d ht hX hn hj hb hD hρ (θ x),
    h.packet_time d ht hX hn hj hb hD hρ (θ x) ho,?_⟩
  · intro t ht' z
    exact h.scalar_pointwise d ht hX hb hj hs.2
      (Icc_subset_Icc_right (Z.endTime x).2 ht') z
  intro k hk
  exact hw k l hk h d ht hX (θ x)

end GsqgSingular.MovingProfile
end
