/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateClock

@[expose] public section

/-!
# Late exterior forcing on every finite trial
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped Filter
open StripTimes (q nextScale)
open PacketBudget (radius cap forcing)
open PreparedYoung (packetGrid)
open TrialUpdate (Trials packetRate packetRate_bounds)
open Scales FrameChain
open scoped ComplexConjugate Real Topology

namespace Late

variable {Y X : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {W : Weights Y} {m : ℕ} {ε α lo ρ C A c H l T : ℝ}
    {a : X → Path} {τ : X → Y → Icc 0 T} {L U : X → Y → ℝ}

/-- All conclusions on the genuine packet grid and physical period.
The term with σ is available on the full complex ball. -/
def Estimates (W : Weights Y) (ε α C H l D : ℝ) (m : ℕ) (a : X → Path)
    (τ : X → Y → Icc 0 T) (L U : X → Y → ℝ)
    (g : X → Graph W ε C H l m → Graph W ε C H l m) : Prop :=
  let G := packetGrid H l
  let K := ENNReal.ofReal (cap C l)
  (∀ z u, ‖u‖ ≤ 1/32 → AnalyticAt ℂ (g z) u ∧ ‖g z u‖ ≤ D) ∧
  (∀ z u v, ‖u‖ ≤ 1/32 → ‖v‖ ≤ 1/32 →
    ‖g z u - g z v‖ ≤ D * ‖u-v‖ ∧
    ∀ σ : C(Y,ℂ), let M := (clock G K W (domain ε) m σ).map
      ‖M (g z u - g z v)‖ ≤ D * ‖M (u-v)‖) ∧
  (∀ z, ∀ d > 0, ∀ᶠ z' in 𝓝 z, ∀ u, ‖u‖ ≤ 1/32 → ‖g z' u - g z u‖ < d) ∧
  (∀ v, Continuous v → (∀ z, ‖v z‖ ≤ 1/32) → Continuous fun z => g z (v z)) ∧
  (∀ z u, ‖u‖ ≤ 1/32 → ∀ t y, (∀ j, atom u t (flip y) (-j) = -atom u t y j) →
    ∀ j, atom (g z u) t (flip y) (-j) = atom (g z u) t y j) ∧
  (∀ z u, ‖u‖ ≤ 1/32 → ∀ t y, (∀ j, atom u t y (-j) = conj (atom u t y j)) →
    (∀ j, atom (g z u) t y (-j) = conj (atom (g z u) t y j)) ∧
    ∀ x, |x| ≤ π*G.N → let E := eval G K W m x t y
      E (g z u) = ((U z t * PreparedYoung.potential α (radius α 20 l) (a z (τ z t))
        (x/L z t,y.val+(E u).re):ℝ):ℂ))

theorem Step.estimates [Nonempty Y] (P : Step W ε α lo ρ C A c l m)
    (Q : Clocks lo ρ A l τ L U) (hs : PreparedYoung.Source c l T a)
    (hp : Fits α A H l) {D : ℝ} (hd : constant m * forcing c l ≤ D) :
    Estimates W ε α C H l D m a τ L U (P.apply Q hs H) := by
  refine ⟨fun z u hu => ⟨P.analytic Q hs H z hu,(P.size Q hs H z hu).trans hd⟩,
    fun z u v hu hv => ⟨(P.lipschitz Q hs H z hu hv).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _)),
      fun σ => (P.weighted Q hs H z σ hu hv).trans
        (mul_le_mul_of_nonneg_right hd (norm_nonneg _))⟩,
    fun z _ h => P.param_uniform Q hs H z h,fun _ hv h => P.continuous Q hs H hv h,
    fun z u hu t y ho => P.symmetric Q hs H z hu t y ho,
    fun z u hu t y ho => ⟨P.hermitian Q hs H z hu t y ho,
      fun _ hx => P.physical Q hs hp z hu t y ho hx⟩⟩

theorem absorption (ha : 1 < α) (hc : 0 < c) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, constant m * forcing (16 * packetRate α c) l ≤
      Real.exp (-(7 * packetRate α c * nextScale l)) := by
  have hr := (packetRate_bounds (zero_lt_one.trans ha) hc).1
  filter_upwards [PacketBudget.tendsto_next.eventually_ge_atTop (constant m / packetRate α c)]
    with l hl
  have h₁ : constant m ≤ packetRate α c * nextScale l := (div_le_iff₀' hr).mp hl
  have h₂ : constant m ≤ Real.exp (packetRate α c * nextScale l) :=
    h₁.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [forcing]
  refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring


/-- Uniform in the stage, truncation, trial parameter, clock, weight
and choice of compact time interval. -/
theorem scaled (ha : 1 < α) (hu : α < 2) (hc : 0 < c) {C₀ : ℝ} (hC : 1 ≤ C₀)
    (hl : 0 < lo) (hH : 0 ≤ H) (he : 0 < ε) (he' : ε ≤ 1/10) (C A : ℝ) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ δ : ℝ, 0 < δ →
    ∀ (Ω : ℕ → Schauder.Window) (B : ℝ) (n i : ℕ)
      (y : Trials Ω α b δ c C₀ → Stage b), FrameChain.Family y →
    ∀ s : ℝ, (∀ z, (y z).admissible c C₀ s i) →
      let l := Scales.L b i
      let f := fun z => TrialYoung.movingData ha hu.le B n i z (y z)
      let D := Real.exp (-(7 * packetRate α c * nextScale l))
      ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
        (W : Weights Y), (∀ t, W.w t = 1) → (∀ t, W.ω t ≤ 1) →
      ∀ ρ ∈ Icc 0 (q l), (∀ t, W.ρ t ≤ ρ) →
      ∀ (τ : Trials Ω α b δ c C₀ → Y → Icc 0 (Scales.T b))
        (L U : Trials Ω α b δ c C₀ → Y → ℝ), Clocks lo ρ A l τ L U →
        ∃ g, Estimates W ε α C H l D m f τ L U g := by
  filter_upwards [PreparedYoung.trial_source ha hu hc hC hl C A m,
    Scales.eventually_all_L (fits ha hu hH A),Scales.eventually_all_L (absorption ha hc m)]
    with b ht hp hd
  intro δ hδ Ω B n i y hy s hs l f D Y _ _ _ W hw hω ρ hρ hr τ L U Q
  obtain ⟨hroom,hf⟩ := ht δ hδ Ω B n i y hy s hs
  have P : Step W ε α lo ρ C A (16*packetRate α c) l m :=
    ⟨he,he',ha,hu,hl,hρ,hroom,hw,hω,hr⟩
  exact ⟨P.apply Q hf H,P.estimates Q hf (hp i) (hd i)⟩

end Late
end GsqgSingular.YoungStrip

